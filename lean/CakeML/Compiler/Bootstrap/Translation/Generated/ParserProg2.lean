import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg1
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

/- HOL4: ptree_opid_v =
  Closure (merge_env parserProg_env_28 (merge_env lexerProg_env_24 init_env)) «v20»
    (Mat (Var (Short «v20»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v19»; Pvar «v18»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v19»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nopid»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v18»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],
                Mat (Var (Short «v17»))
                  [(Pcon (SOME (Short «Lf»)) [Pvar «v13»],
                    Mat (Var (Short «v16»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Mat (Var (Short «v13»))
                          [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                            Mat (Var (Short «v10»))
                              [(Pcon (SOME (Short «Tok»)) [Pvar «v7»],
                                App Opapp
                                  [App Opapp
                                     [Var (Short «option_choice»);
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «option_choice»);
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «option_choice»);
                                                  Mat (App Opapp [Var (Short «destalphat»); Var (Short «v7»)])
                                                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                     (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                                      App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «ifm»);
                                                               App Opapp
                                                                 [Var (Short «isconstructor»);
                                                                  App Explode [Var (Short «v2»)]]];
                                                            Con (SOME (Short «Some»))
                                                              [Con (SOME (Long «Ast» (Short «Con»)))
                                                                 [Con (SOME (Short «Some»))
                                                                    [Con (SOME (Long «Ast» (Short «Short»)))
                                                                       [Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]]];
                                                         Con (SOME (Short «Some»))
                                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                                              [Con (SOME (Long «Ast» (Short «Short»)))
                                                                 [Var (Short «v2»)]]]])]];
                                               Mat (App Opapp [Var (Short «destsymbolt»); Var (Short «v7»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                   App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «ifm»);
                                                            App Opapp
                                                              [Var (Short «issymbolicconstructor»);
                                                               App Explode [Var (Short «v3»)]]];
                                                         Con (SOME (Short «Some»))
                                                           [Con (SOME (Long «Ast» (Short «Con»)))
                                                              [Con (SOME (Short «Some»))
                                                                 [Con (SOME (Long «Ast» (Short «Short»)))
                                                                    [Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]]];
                                                      Con (SOME (Short «Some»))
                                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                                           [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v3»)]]]])]]];
                                         Mat (App Opapp [Var (Short «destlongidt»); Var (Short «v7»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                             Mat (Var (Short «v6»))
                                               [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                 App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «ifm»);
                                                          App Opapp
                                                            [Var (Short «isconstructor»);
                                                             App Explode [Var (Short «v4»)]]];
                                                       Con (SOME (Short «Some»))
                                                         [Con (SOME (Long «Ast» (Short «Con»)))
                                                            [Con (SOME (Short «Some»))
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «long_short»); Var (Short «v5»)];
                                                                   Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]];
                                                    Con (SOME (Short «Some»))
                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [App Opapp
                                                            [App Opapp [Var (Short «long_short»); Var (Short «v5»)];
                                                             Var (Short «v4»)]]]])])]]];
                                   If
                                     (App Equality [Var (Short «v7»); Con (SOME (Long «lexerProg» (Short «Start»))) []])
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «ifm»);
                                               App Opapp
                                                 [Var (Short «issymbolicconstructor»);
                                                  Con (SOME (Short «::»)) [Lit (Char #"*"); Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «Some»))
                                              [Con (SOME (Long «Ast» (Short «Con»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «*»)]];
                                                  Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «*»)]]]])
                                     (If
                                        (App Equality
                                           [Var (Short «v7»); Con (SOME (Long «lexerProg» (Short «Equalst»))) []])
                                        (Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «=»)]]])
                                        (Con (SOME (Short «None»)) []))]);
                               (Pcon (SOME (Short «Nt»)) [Pvar «v8»],Con (SOME (Short «None»)) [])])]);
                       (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) [])]);
                   (Pcon (SOME (Short «Nd»)) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_opid_v : v :=
  Closure (merge_env parserProg_env_28 (merge_env lexerProg_env_24 init_env)) (implode (lit "v20"))
    (Mat (Ident («namespace».Short (implode (lit "v20"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v19")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nopid")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v18"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                  Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v13"))],
                        Mat (Ident («namespace».Short (implode (lit "v16"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Mat (Ident («namespace».Short (implode (lit "v13"))))
                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Tok"))))
                                            [Pvar (implode (lit "v7"))],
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
                                                                  Mat
                                                                    (App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "destalphat"))),
                                                                        Ident («namespace».Short (implode (lit "v7")))])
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
                                                                          [Pvar (implode (lit "v2"))],
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "ifm"))),
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "isconstructor"))),
                                                                                        App Explode
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v2")))]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Con")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Some"))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode (lit "Ast"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Short")))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v2")))]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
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
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "v2")))]]]])]],
                                                              Mat
                                                                (App Opapp
                                                                  [Ident
                                                                      («namespace».Short (implode (lit "destsymbolt"))),
                                                                    Ident («namespace».Short (implode (lit "v7")))])
                                                                [(Pcon (some («namespace».Short (implode (lit "None"))))
                                                                      [],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []),
                                                                  (Pcon
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Pvar (implode (lit "v3"))],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "ifm"))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "issymbolicconstructor"))),
                                                                                    App Explode
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))]]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Some"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Con")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Some"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Short")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v3")))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Some"))))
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
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))]]]])]]],
                                                      Mat
                                                        (App Opapp
                                                          [Ident («namespace».Short (implode (lit "destlongidt"))),
                                                            Ident («namespace».Short (implode (lit "v7")))])
                                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                            Con (some («namespace».Short (implode (lit "None")))) []),
                                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                              [Pvar (implode (lit "v6"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v5")),
                                                                      Pvar (implode (lit "v4"))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "ifm"))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "isconstructor"))),
                                                                                  App Explode
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4")))]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Con")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "long_short"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v5")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v4")))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "long_short"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))]]]])])]]],
                                              If
                                                (App Equality
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "lexerProg"))
                                                          («namespace».Short (implode (lit "Start")))))
                                                      []])
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "ifm"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "issymbolicconstructor"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 42)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Con")))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Short")))))
                                                                      [Lit (StrLit (implode (lit "*")))]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [Lit (StrLit (implode (lit "*")))]]]])
                                                (If
                                                  (App Equality
                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "lexerProg"))
                                                            («namespace».Short (implode (lit "Equalst")))))
                                                        []])
                                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [Lit (StrLit (implode (lit "=")))]]])
                                                  (Con (some («namespace».Short (implode (lit "None")))) []))]),
                                        (Pcon (some («namespace».Short (implode (lit "Nt"))))
                                            [Pvar (implode (lit "v8"))],
                                          Con (some («namespace».Short (implode (lit "None")))) [])])]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              Con (some («namespace».Short (implode (lit "None")))) [])]),
                      (Pcon (some («namespace».Short (implode (lit "Nd"))))
                          [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_29 = write «ptree_opid» ptree_opid_v parserProg_env_28 -/
def parserProg_env_29 : sem_env v := write (implode (lit "ptree_opid")) ptree_opid_v parserProg_env_28

/- HOL4: eseq_encode_v =
  Recclosure (merge_env parserProg_env_29 (merge_env lexerProg_env_24 init_env))
    [(«eseq_encode»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v4»))
            [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v5»)]);
             (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
              Mat (App Opapp [Var (Short «eseq_encode»); Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Short «Some»))
                    [Con (SOME (Long «Ast» (Short «Let»)))
                       [Con (SOME (Short «None»)) []; Var (Short «v5»); Var (Short «v1»)]])])])])] «eseq_encode» -/
def eseq_encode_v : v :=
  Recclosure (merge_env parserProg_env_29 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "eseq_encode"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "eseq_encode"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2")))]])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "None")))) [],
                                  Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "eseq_encode"))

/- HOL4: parserProg_env_30 = write «eseq_encode» eseq_encode_v parserProg_env_29 -/
def parserProg_env_30 : sem_env v := write (implode (lit "eseq_encode")) eseq_encode_v parserProg_env_29

/- HOL4: letfrompat_v =
  Closure (merge_env parserProg_env_30 (merge_env lexerProg_env_24 init_env)) «v11»
    (Fun «v12»
       (Fun «v10»
          (Mat (Var (Short «v11»))
             [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
               Con (SOME (Long «Ast» (Short «Let»)))
                 [Con (SOME (Short «None»)) []; Var (Short «v12»); Var (Short «v10»)]);
              (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
               Con (SOME (Long «Ast» (Short «Let»)))
                 [Con (SOME (Short «Some»)) [Var (Short «v1»)]; Var (Short «v12»); Var (Short «v10»)]);
              (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Var (Short «v12»);
                  Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Var (Short «v12»);
                  Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Var (Short «v12»);
                  Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Var (Short «v12»);
                  Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Var (Short «v12»);
                  Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «[]»)) []]])]))) -/
def letfrompat_v : v :=
  Closure (merge_env parserProg_env_30 (merge_env lexerProg_env_24 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Fun (implode (lit "v10"))
        (Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Con (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v12"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v12"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v12"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v12"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v12"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]])])))

/- HOL4: parserProg_env_31 = write «letfrompat» letfrompat_v parserProg_env_30 -/
def parserProg_env_31 : sem_env v := write (implode (lit "letfrompat")) letfrompat_v parserProg_env_30

/- HOL4: let_dec_exp_v =
  Closure (merge_env parserProg_env_31 (merge_env lexerProg_env_24 init_env)) «v7»
    (Fun «v6»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Letval»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «letfrompat»); Var (Short «v2»)]; Var (Short «v1»)]; Var (Short «v6»)]);
           (Pcon (SOME (Short «Letfun»)) [Pvar «v3»],
            Con (SOME (Long «Ast» (Short «Letrec»))) [Var (Short «v3»); Var (Short «v6»)]);
           (Pcon (SOME (Short «Letopen»)) [Pvar «v5»; Pvar «v4»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v4»); Var (Short «v6»)]; Var (Short «v5»)])])) -/
def let_dec_exp_v : v :=
  Closure (merge_env parserProg_env_31 (merge_env lexerProg_env_24 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Letval"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "letfrompat"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v6")))]),
          (Pcon (some («namespace».Short (implode (lit "Letfun")))) [Pvar (implode (lit "v3"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v6")))]),
          (Pcon (some («namespace».Short (implode (lit "Letopen"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5")))])]))

/- HOL4: parserProg_env_32 = write «let_dec_exp» let_dec_exp_v parserProg_env_31 -/
def parserProg_env_32 : sem_env v := write (implode (lit "let_dec_exp")) let_dec_exp_v parserProg_env_31

/- HOL4: strip_loc_expr_v =
  Recclosure (merge_env parserProg_env_32 (merge_env lexerProg_env_24 init_env))
    [(«strip_loc_expr»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con NONE [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v1»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Handle»))) [Var (Short «v3»); Var (Short «v2»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          Con NONE [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v4»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v6»); Var (Short «v5»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
          Con NONE [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v7»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v9»); Var (Short «v8»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v11»); Var (Short «v10»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Log»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «If»))) [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v19»); Var (Short «v18»)]; Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Let»))) [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Letrec»))) [Var (Short «v24»); Var (Short «v23»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Tannot»))) [Var (Short «v26»); Var (Short «v25»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v30»; Pvar «v29»],
          Mat (App Opapp [Var (Short «strip_loc_expr»); Var (Short «v30»)])
            [(Pcon NONE [Pvar «v28»; Pvar «v27»],
              Con NONE [Var (Short «v28»); Con (SOME (Short «Some»)) [Var (Short «v29»)]])]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v32»; Pvar «v31»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v32»); Var (Short «v31»)];
             Con (SOME (Short «None»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v34»; Pvar «v33»],
          Con NONE
            [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v34»); Var (Short «v33»)];
             Con (SOME (Short «None»)) []])])] «strip_loc_expr» -/
def strip_loc_expr_v : v :=
  Recclosure (merge_env parserProg_env_32 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "strip_loc_expr"), implode (lit "v35"),
        Mat (Ident («namespace».Short (implode (lit "v35"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Ident («namespace».Short (implode (lit "v4")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v7"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                      Ident («namespace».Short (implode (lit "v12")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v16"))),
                      Ident («namespace».Short (implode (lit "v15")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Ident («namespace».Short (implode (lit "v19"))), Ident («namespace».Short (implode (lit "v18")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Ident («namespace».Short (implode (lit "v22"))), Ident («namespace».Short (implode (lit "v21"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Ident («namespace».Short (implode (lit "v24"))), Ident («namespace».Short (implode (lit "v23")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Ident («namespace».Short (implode (lit "v26"))), Ident («namespace».Short (implode (lit "v25")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "strip_loc_expr"))),
                    Ident («namespace».Short (implode (lit "v30")))])
                [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                    Con none
                      [Ident («namespace».Short (implode (lit "v28"))),
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v29")))]])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Ident («namespace».Short (implode (lit "v32"))), Ident («namespace».Short (implode (lit "v31")))],
                  Con (some («namespace».Short (implode (lit "None")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              Con none
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Ident («namespace».Short (implode (lit "v34"))), Ident («namespace».Short (implode (lit "v33")))],
                  Con (some («namespace».Short (implode (lit "None")))) []])])]
    (implode (lit "strip_loc_expr"))

/- HOL4: parserProg_env_33 = write «strip_loc_expr» strip_loc_expr_v parserProg_env_32 -/
def parserProg_env_33 : sem_env v := write (implode (lit "strip_loc_expr")) strip_loc_expr_v parserProg_env_32

/- HOL4: dest_conk_v =
  Closure (merge_env parserProg_env_33 (merge_env lexerProg_env_24 init_env)) «v33»
    (Fun «v34»
       (Fun «v35»
          (Mat (Var (Short «v33»))
             [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
               App Opapp [App Opapp [Var (Short «v34»); Var (Short «v6»)]; Var (Short «v5»)]);
              (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],Var (Short «v35»));
              (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],Var (Short «v35»))]))) -/
def dest_conk_v : v :=
  Closure (merge_env parserProg_env_33 (merge_env lexerProg_env_24 init_env)) (implode (lit "v33"))
    (Fun (implode (lit "v34"))
      (Fun (implode (lit "v35"))
        (Mat (Ident («namespace».Short (implode (lit "v33"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v4"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v34"))), Ident («namespace».Short (implode (lit "v6")))],
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [Pvar (implode (lit "v7"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
              Ident («namespace».Short (implode (lit "v35")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              Ident («namespace».Short (implode (lit "v35"))))])))

/- HOL4: parserProg_env_34 = write «dest_conk» dest_conk_v parserProg_env_33 -/
def parserProg_env_34 : sem_env v := write (implode (lit "dest_conk")) dest_conk_v parserProg_env_33

/- HOL4: optlannot_v =
  Closure (merge_env parserProg_env_34 (merge_env lexerProg_env_24 init_env)) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            Con (SOME (Long «Ast» (Short «Lannot»))) [Var (Short «v2»); Var (Short «v1»)])])) -/
def optlannot_v : v :=
  Closure (merge_env parserProg_env_34 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: parserProg_env_35 = write «optlannot» optlannot_v parserProg_env_34 -/
def parserProg_env_35 : sem_env v := write (implode (lit "optlannot")) optlannot_v parserProg_env_34

/- HOL4: merge_locsopt_v =
  Closure (merge_env parserProg_env_35 (merge_env lexerProg_env_24 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Long «Ast» (Short «Nolocs»))) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Locs»))) [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon (SOME (Long «Ast» (Short «Nolocs»))) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Long «Ast» (Short «Locs»))) [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Some»))
                          [Con (SOME (Long «Ast» (Short «Locs»))) [Var (Short «v5»); Var (Short «v1»)]])])])])])) -/
def merge_locsopt_v : v :=
  Closure (merge_env parserProg_env_35 (merge_env lexerProg_env_24 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Locs")))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Locs")))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Locs")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])])]))

/- HOL4: parserProg_env_36 = write «merge_locsopt» merge_locsopt_v parserProg_env_35 -/
def parserProg_env_36 : sem_env v := write (implode (lit "merge_locsopt")) merge_locsopt_v parserProg_env_35

/- HOL4: destffiop_v =
  Closure (merge_env parserProg_env_36 (merge_env lexerProg_env_24 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Long «Ast» (Short «Arith»))) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindexarith»))) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindextest»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Fromto»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Equality»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Polycompare»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ptreq»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Test»))) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Opapp»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Opassign»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Opref»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Opderef»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8alloc»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8length»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8scaneq»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8scanneq»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8update»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copystrstr»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copystraw8»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8str»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8aw8»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyvecvec»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyvecarr»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyarrvec»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Copyarrarr»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Xoraw8str_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Implode»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Explode»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strsub»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strlen»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strscaneq»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strscanneq»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strcat»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Vfromlist»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Vsub»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Vlength»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aalloc»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aallocempty»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aallocfixed»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Asub»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Alength»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aupdate»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Strsub_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Vsub_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Asub_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aupdate_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8update_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit_unsafe»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Thunkop»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Listappend»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Configgc»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ffi»))) [Pvar «v10»],Con (SOME (Short «Some»)) [Var (Short «v10»)]);
        (Pcon (SOME (Long «Ast» (Short «Eval»))) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «Ast» (Short «Env_id»))) [],Con (SOME (Short «None»)) [])]) -/
def destffiop_v : v :=
  Closure (merge_env parserProg_env_36 (merge_env lexerProg_env_24 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
            [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v10")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_37 = write «destffiop» destffiop_v parserProg_env_36 -/
def parserProg_env_37 : sem_env v := write (implode (lit "destffiop")) destffiop_v parserProg_env_36

/- HOL4: mkast_app_v =
  Closure (merge_env parserProg_env_37 (merge_env lexerProg_env_24 init_env)) «v42»
    (Fun «v43»
       (Let (SOME «v41») (App Opapp [Var (Short «strip_loc_expr»); Var (Short «v42»)])
          (Mat (Var (Short «v41»))
             [(Pcon NONE [Pvar «v40»; Pvar «v39»],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «dest_conk»); Var (Short «v40»)];
                     Fun «v5»
                       (Fun «v4»
                          (If
                             (Log Andalso
                                (App Equality
                                   [Var (Short «v5»);
                                    Con (SOME (Short «Some»))
                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «Ref»)]]])
                                (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v4»)]))
                             (Con (SOME (Long «Ast» (Short «App»)))
                                [Con (SOME (Long «Ast» (Short «Opref»))) [];
                                 Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]])
                             (Let (SOME «v3») (App Opapp [Var (Short «strip_loc_expr»); Var (Short «v43»)])
                                (Mat (Var (Short «v3»))
                                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «optlannot»);
                                           App Opapp
                                             [App Opapp [Var (Short «merge_locsopt»); Var (Short «v39»)];
                                              Var (Short «v1»)]];
                                        Con (SOME (Long «Ast» (Short «Con»)))
                                          [Var (Short «v5»);
                                           App ListAppend
                                             [Var (Short «v4»);
                                              Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]])]))))];
                  Mat (Var (Short «v40»))
                    [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v6»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v8»; Pvar «v7»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v9»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v11»; Pvar «v10»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v12»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v14»; Pvar «v13»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v17»; Pvar «v16»],
                      Mat (App Opapp [Var (Short «destffiop»); Var (Short «v17»)])
                        [(Pcon (SOME (Short «None»)) [],
                          Con (SOME (Long «Ast» (Short «App»)))
                            [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                             Con (SOME (Short «::»))
                               [Var (Short «v42»);
                                Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                          Con (SOME (Long «Ast» (Short «App»)))
                            [Var (Short «v17»);
                             App ListAppend
                               [Var (Short «v16»);
                                Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]])]);
                     (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v25»; Pvar «v24»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v30»; Pvar «v29»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v32»; Pvar «v31»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v34»; Pvar «v33»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v36»; Pvar «v35»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]]);
                     (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v38»; Pvar «v37»],
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]]])]])]))) -/
def mkast_app_v : v :=
  Closure (merge_env parserProg_env_37 (merge_env lexerProg_env_24 init_env)) (implode (lit "v42"))
    (Fun (implode (lit "v43"))
      (Let (some (implode (lit "v41")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "strip_loc_expr"))), Ident («namespace».Short (implode (lit "v42")))])
        (Mat (Ident («namespace».Short (implode (lit "v41"))))
          [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "dest_conk"))),
                          Ident («namespace».Short (implode (lit "v40")))],
                      Fun (implode (lit "v5"))
                        (Fun (implode (lit "v4"))
                          (If
                            (Log Andalso
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Lit (StrLit (implode (lit "Ref")))]]])
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "null")))),
                                  Ident («namespace».Short (implode (lit "v4")))]))
                            (Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opref")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Let (some (implode (lit "v3")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "strip_loc_expr"))),
                                  Ident («namespace».Short (implode (lit "v43")))])
                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "optlannot"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "merge_locsopt"))),
                                                    Ident («namespace».Short (implode (lit "v39")))],
                                                Ident («namespace».Short (implode (lit "v1")))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Ident («namespace».Short (implode (lit "v5"))),
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))))],
                  Mat (Ident («namespace».Short (implode (lit "v40"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                          [Pvar (implode (lit "v6"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                          [Pvar (implode (lit "v9"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Pvar (implode (lit "v12"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "destffiop"))),
                              Ident («namespace».Short (implode (lit "v17")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opapp")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v42"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v43"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Ident («namespace».Short (implode (lit "v17"))),
                                  App ListAppend
                                    [Ident («namespace».Short (implode (lit "v16"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v43"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                          [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                          [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                          [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                          [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                          [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                          [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                          [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]])]])])))

/- HOL4: parserProg_env_38 = write «mkast_app» mkast_app_v parserProg_env_37 -/
def parserProg_env_38 : sem_env v := write (implode (lit "mkast_app")) mkast_app_v parserProg_env_37

/- HOL4: singlesymp_v =
  Closure (merge_env parserProg_env_38 (merge_env lexerProg_env_24 init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat
                  (Mat
                     (Mat (App Opapp [Var (Short «destlf»); Var (Short «v7»)])
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «desttok»); Var (Short «v1»)])])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v2»],App Opapp [Var (Short «destsymbolt»); Var (Short «v2»)])])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                    If (App Opapp [Var (Short «v8»); Var (Short «v3»)])
                      (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v3»)]])
                      (Con (SOME (Short «None»)) []))]);
               (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])) -/
def singlesymp_v : v :=
  Closure (merge_env parserProg_env_38 (merge_env lexerProg_env_24 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat
                    (Mat
                      (Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "destlf"))),
                            Ident («namespace».Short (implode (lit "v7")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "desttok"))),
                                Ident («namespace».Short (implode (lit "v1")))])])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "destsymbolt"))),
                              Ident («namespace».Short (implode (lit "v2")))])])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                        If
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Ident («namespace».Short (implode (lit "v3")))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Ident («namespace».Short (implode (lit "v3")))]])
                          (Con (some («namespace».Short (implode (lit "None")))) []))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "None")))) [])])]))

/- HOL4: parserProg_env_39 = write «singlesymp» singlesymp_v parserProg_env_38 -/
def parserProg_env_39 : sem_env v := write (implode (lit "singlesymp")) singlesymp_v parserProg_env_38

/- HOL4: validmultsym_v =
  Closure (merge_env parserProg_env_39 (merge_env lexerProg_env_24 init_env)) «v1»
    (Log Orelse
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «isPrefix»));
              Con (SOME (Short «::»)) [Lit (Char #"/"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
       (Log Orelse
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «isPrefix»));
                 Con (SOME (Short «::»)) [Lit (Char #"*"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
          (Log Orelse
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «isPrefix»));
                    Con (SOME (Short «::»)) [Lit (Char #"%"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «isPrefix»));
                    Con (SOME (Short «::»)) [Lit (Char #"&"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])))) -/
def validmultsym_v : v :=
  Closure (merge_env parserProg_env_39 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Log Orelse
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 47)), Con (some («namespace».Short (implode (lit "[]")))) []]],
          Ident («namespace».Short (implode (lit "v1")))])
      (Log Orelse
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 42)), Con (some («namespace».Short (implode (lit "[]")))) []]],
            Ident («namespace».Short (implode (lit "v1")))])
        (Log Orelse
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 37)), Con (some («namespace».Short (implode (lit "[]")))) []]],
              Ident («namespace».Short (implode (lit "v1")))])
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 38)), Con (some («namespace».Short (implode (lit "[]")))) []]],
              Ident («namespace».Short (implode (lit "v1")))]))))

/- HOL4: parserProg_env_40 = write «validmultsym» validmultsym_v parserProg_env_39 -/
def parserProg_env_40 : sem_env v := write (implode (lit "validmultsym")) validmultsym_v parserProg_env_39

/- HOL4: validlistsym_v =
  Closure (merge_env parserProg_env_40 (merge_env lexerProg_env_24 init_env)) «v1»
    (Log Orelse
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «isPrefix»));
              Con (SOME (Short «::»)) [Lit (Char #"@"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
       (Log Andalso
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «isPrefix»));
                 Con (SOME (Short «::»)) [Lit (Char #":"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
          (Log Andalso
             (App (Test (Compare Leq) IntT)
                [Lit (IntLit 2); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]])
             (App (Arith Not BoolT)
                [App Equality
                   [Var (Short «v1»);
                    Con (SOME (Short «::»))
                      [Lit (Char #":"); Con (SOME (Short «::»)) [Lit (Char #"="); Con (SOME (Short «[]»)) []]]]])))) -/
def validlistsym_v : v :=
  Closure (merge_env parserProg_env_40 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Log Orelse
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 64)), Con (some («namespace».Short (implode (lit "[]")))) []]],
          Ident («namespace».Short (implode (lit "v1")))])
      (Log Andalso
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 58)), Con (some («namespace».Short (implode (lit "[]")))) []]],
            Ident («namespace».Short (implode (lit "v1")))])
        (Log Andalso
          (App (Test (Compare Leq) IntT)
            [Lit (IntLit (int_of_num 2)),
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v1")))]])
          (App (Arith ast.Not BoolT)
            [App Equality
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 58)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 61)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: parserProg_env_41 = write «validlistsym» validlistsym_v parserProg_env_40 -/
def parserProg_env_41 : sem_env v := write (implode (lit "validlistsym")) validlistsym_v parserProg_env_40

/- HOL4: validrelsym_v =
  Closure (merge_env parserProg_env_41 (merge_env lexerProg_env_24 init_env)) «v1»
    (Log Orelse
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «isPrefix»));
              Con (SOME (Short «::»)) [Lit (Char #"<"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
       (Log Orelse
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «isPrefix»));
                 Con (SOME (Short «::»)) [Lit (Char #">"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
          (Log Andalso
             (App (Test (Compare Leq) IntT)
                [Lit (IntLit 2); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]])
             (Log Orelse
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «isPrefix»));
                       Con (SOME (Short «::»)) [Lit (Char #"="); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)])
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «isPrefix»));
                       Con (SOME (Short «::»)) [Lit (Char #"~"); Con (SOME (Short «[]»)) []]]; Var (Short «v1»)]))))) -/
def validrelsym_v : v :=
  Closure (merge_env parserProg_env_41 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Log Orelse
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 60)), Con (some («namespace».Short (implode (lit "[]")))) []]],
          Ident («namespace».Short (implode (lit "v1")))])
      (Log Orelse
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 62)), Con (some («namespace».Short (implode (lit "[]")))) []]],
            Ident («namespace».Short (implode (lit "v1")))])
        (Log Andalso
          (App (Test (Compare Leq) IntT)
            [Lit (IntLit (int_of_num 2)),
              App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v1")))]])
          (Log Orelse
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 61)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                Ident («namespace».Short (implode (lit "v1")))])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "isPrefix")))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 126)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                Ident («namespace».Short (implode (lit "v1")))])))))

/- HOL4: parserProg_env_42 = write «validrelsym» validrelsym_v parserProg_env_41 -/
def parserProg_env_42 : sem_env v := write (implode (lit "validrelsym")) validrelsym_v parserProg_env_41

/- HOL4: ptree_op_v =
  Closure (merge_env parserProg_env_42 (merge_env lexerProg_env_24 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v7»; Pvar «v6»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v7»)];
               Con (SOME (Short «Inl»)) [Con (SOME (Short «Nmultops»)) []]])
           (If
              (App Opapp
                 [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                  Con (SOME (Short «::»)) [Con (SOME (Long «lexerProg» (Short «Start»))) []; Con (SOME (Short «[]»)) []]])
              (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «*»)]])
              (If
                 (App Opapp
                    [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «lexerProg» (Short «Alphat»))) [Lit (StrLit «mod»)]; Con (SOME (Short «[]»)) []]])
                 (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «mod»)]])
                 (If
                    (App Opapp
                       [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «lexerProg» (Short «Alphat»))) [Lit (StrLit «div»)];
                           Con (SOME (Short «[]»)) []]])
                    (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «div»)]])
                    (App Opapp
                       [App Opapp
                          [Var (Short «singlesymp»);
                           App Opapp
                             [App Opapp [Var (Short «o»); Var (Short «validmultsym»)];
                              Fun «v2» (App Explode [Var (Short «v2»)])]]; Var (Short «v6»)]))))
           (If
              (App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v7»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Naddops»)) []]])
              (App Opapp
                 [App Opapp
                    [Var (Short «singlesymp»);
                     App Opapp
                       [App Opapp [Var (Short «o»); Var (Short «validaddsym»)];
                        Fun «v3» (App Explode [Var (Short «v3»)])]]; Var (Short «v6»)])
              (If
                 (App Equality
                    [App Opapp [Var (Short «fst»); Var (Short «v7»)];
                     Con (SOME (Short «Inl»)) [Con (SOME (Short «Nlistops»)) []]])
                 (App Opapp
                    [App Opapp
                       [Var (Short «singlesymp»);
                        App Opapp
                          [App Opapp [Var (Short «o»); Var (Short «validlistsym»)];
                           Fun «v4» (App Explode [Var (Short «v4»)])]]; Var (Short «v6»)])
                 (If
                    (App Equality
                       [App Opapp [Var (Short «fst»); Var (Short «v7»)];
                        Con (SOME (Short «Inl»)) [Con (SOME (Short «Nrelops»)) []]])
                    (App Opapp
                       [App Opapp
                          [Var (Short «option_choice»);
                           App Opapp
                             [App Opapp
                                [Var (Short «singlesymp»);
                                 App Opapp
                                   [App Opapp [Var (Short «o»); Var (Short «validrelsym»)];
                                    Fun «v5» (App Explode [Var (Short «v5»)])]]; Var (Short «v6»)]];
                        If
                          (App Opapp
                             [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «lexerProg» (Short «Equalst»))) []; Con (SOME (Short «[]»)) []]])
                          (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «=»)]])
                          (Con (SOME (Short «None»)) [])])
                    (If
                       (App Equality
                          [App Opapp [Var (Short «fst»); Var (Short «v7»)];
                           Con (SOME (Short «Inl»)) [Con (SOME (Short «Ncompops»)) []]])
                       (If
                          (App Opapp
                             [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «lexerProg» (Short «Symbolt»))) [Lit (StrLit «:=»)];
                                 Con (SOME (Short «[]»)) []]])
                          (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «:=»)]])
                          (If
                             (App Opapp
                                [App Opapp [Var (Short «tokcheckl»); Var (Short «v6»)];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «lexerProg» (Short «Alphat»))) [Lit (StrLit «o»)];
                                    Con (SOME (Short «[]»)) []]])
                             (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «o»)]])
                             (Con (SOME (Short «None»)) []))) (Con (SOME (Short «None»)) []))))))]) -/
def ptree_op_v : v :=
  Closure (merge_env parserProg_env_42 (merge_env lexerProg_env_24 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v7")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Nmultops")))) []]])
            (If
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "tokcheckl"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start")))))
                        [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              (Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [Lit (StrLit (implode (lit "*")))]])
              (If
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "tokcheckl"))),
                        Ident («namespace».Short (implode (lit "v6")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
                          [Lit (StrLit (implode (lit "mod")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [Lit (StrLit (implode (lit "mod")))]])
                (If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "tokcheckl"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "lexerProg"))
                                («namespace».Short (implode (lit "Alphat")))))
                            [Lit (StrLit (implode (lit "div")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [Lit (StrLit (implode (lit "div")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "singlesymp"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "o"))),
                                  Ident («namespace».Short (implode (lit "validmultsym")))],
                              Fun (implode (lit "v2")) (App Explode [Ident («namespace».Short (implode (lit "v2")))])]],
                      Ident («namespace».Short (implode (lit "v6")))]))))
            (If
              (App Equality
                [App Opapp
                    [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "Inl"))))
                    [Con (some («namespace».Short (implode (lit "Naddops")))) []]])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "singlesymp"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "o"))),
                              Ident («namespace».Short (implode (lit "validaddsym")))],
                          Fun (implode (lit "v3")) (App Explode [Ident («namespace».Short (implode (lit "v3")))])]],
                  Ident («namespace».Short (implode (lit "v6")))])
              (If
                (App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v7")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nlistops")))) []]])
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "singlesymp"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "o"))),
                                Ident («namespace».Short (implode (lit "validlistsym")))],
                            Fun (implode (lit "v4")) (App Explode [Ident («namespace».Short (implode (lit "v4")))])]],
                    Ident («namespace».Short (implode (lit "v6")))])
                (If
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "fst"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "Nrelops")))) []]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "option_choice"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "singlesymp"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "o"))),
                                          Ident («namespace».Short (implode (lit "validrelsym")))],
                                      Fun (implode (lit "v5"))
                                        (App Explode [Ident («namespace».Short (implode (lit "v5")))])]],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      If
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "lexerProg"))
                                      («namespace».Short (implode (lit "Equalst")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "=")))]])
                        (Con (some («namespace».Short (implode (lit "None")))) [])])
                  (If
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Ncompops")))) []]])
                    (If
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "tokcheckl"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "lexerProg"))
                                    («namespace».Short (implode (lit "Symbolt")))))
                                [Lit (StrLit (implode (lit ":=")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit ":=")))]])
                      (If
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "lexerProg"))
                                      («namespace».Short (implode (lit "Alphat")))))
                                  [Lit (StrLit (implode (lit "o")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "o")))]])
                        (Con (some («namespace».Short (implode (lit "None")))) [])))
                    (Con (some («namespace».Short (implode (lit "None")))) []))))))])

/- HOL4: parserProg_env_43 = write «ptree_op» ptree_op_v parserProg_env_42 -/
def parserProg_env_43 : sem_env v := write (implode (lit "ptree_op")) ptree_op_v parserProg_env_42

/- HOL4: mk_binop_v =
  Closure (merge_env parserProg_env_43 (merge_env lexerProg_env_24 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If (App Equality [Var (Short «v3»); Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]])
             (Con (SOME (Long «Ast» (Short «Con»)))
                [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                 Con (SOME (Short «::»))
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])
             (Con (SOME (Long «Ast» (Short «App»)))
                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «App»)))
                      [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v3»)];
                          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])))) -/
def mk_binop_v : v :=
  Closure (merge_env parserProg_env_43 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (If
          (App Equality
            [Ident («namespace».Short (implode (lit "v3"))),
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Lit (StrLit (implode (lit "::")))]])
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                    [Lit (StrLit (implode (lit "::")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]))))

/- HOL4: parserProg_env_44 = write «mk_binop» mk_binop_v parserProg_env_43 -/
def parserProg_env_44 : sem_env v := write (implode (lit "mk_binop")) mk_binop_v parserProg_env_43

/- HOL4: tuplify_v =
  Closure (merge_env parserProg_env_44 (merge_env lexerProg_env_24 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v4»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Some»))
               [Con (SOME (Long «Ast» (Short «Attup»)))
                  [Con (SOME (Short «::»))
                     [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])]) -/
def tuplify_v : v :=
  Closure (merge_env parserProg_env_44 (merge_env lexerProg_env_24 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v4")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]]]])])])

/- HOL4: parserProg_env_45 = write «tuplify» tuplify_v parserProg_env_44 -/
def parserProg_env_45 : sem_env v := write (implode (lit "tuplify")) tuplify_v parserProg_env_44

/- HOL4: ptree_uqtyop_v =
  Closure (merge_env parserProg_env_45 (merge_env lexerProg_env_24 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v9»; Pvar «v8»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v9»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nuqtyop»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (App Opapp [Var (Short «destlf»); Var (Short «v7»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                        Mat (App Opapp [Var (Short «desttok»); Var (Short «v3»)])
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                            App Opapp
                              [App Opapp
                                 [Var (Short «option_choice»); App Opapp [Var (Short «destsymbolt»); Var (Short «v2»)]];
                               App Opapp [Var (Short «destalphat»); Var (Short «v2»)]])])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_uqtyop_v : v :=
  Closure (merge_env parserProg_env_45 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v9")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Nuqtyop")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "destlf"))),
                              Ident («namespace».Short (implode (lit "v7")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "desttok"))),
                                    Ident («namespace».Short (implode (lit "v3")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "option_choice"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "destsymbolt"))),
                                                Ident («namespace».Short (implode (lit "v2")))]],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "destalphat"))),
                                            Ident («namespace».Short (implode (lit "v2")))]])])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_46 = write «ptree_uqtyop» ptree_uqtyop_v parserProg_env_45 -/
def parserProg_env_46 : sem_env v := write (implode (lit "ptree_uqtyop")) ptree_uqtyop_v parserProg_env_45

/- HOL4: ptree_tyop_v =
  Closure (merge_env parserProg_env_46 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Ntyop»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [App Opapp
                         [Var (Short «option_choice»);
                          Mat
                            (Mat
                               (Mat (App Opapp [Var (Short «destlf»); Var (Short «v11»)])
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                    App Opapp [Var (Short «desttok»); Var (Short «v2»)])])
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 App Opapp [Var (Short «destlongidt»); Var (Short «v3»)])])
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                              Mat (Var (Short «v6»))
                                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                  Con (SOME (Short «Some»))
                                    [App Opapp
                                       [App Opapp [Var (Short «long_short»); Var (Short «v5»)]; Var (Short «v4»)]])])]];
                       Mat (App Opapp [Var (Short «ptree_uqtyop»); Var (Short «v11»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                           Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v7»)]])]]);
                   (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_tyop_v : v :=
  Closure (merge_env parserProg_env_46 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
    (Mat (Ident («namespace».Short (implode (lit "v14"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          If
            (App (Arith ast.Not BoolT)
              [App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "fst"))),
                        Ident («namespace».Short (implode (lit "v13")))],
                    Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con (some («namespace».Short (implode (lit "Ntyop")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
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
                                Mat
                                  (Mat
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "destlf"))),
                                          Ident («namespace».Short (implode (lit "v11")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v2"))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "desttok"))),
                                              Ident («namespace».Short (implode (lit "v2")))])])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v3"))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "destlongidt"))),
                                            Ident («namespace».Short (implode (lit "v3")))])])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "long_short"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]])])]],
                            Mat
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "ptree_uqtyop"))),
                                  Ident («namespace».Short (implode (lit "v11")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Ident («namespace».Short (implode (lit "v7")))]])]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_47 = write «ptree_tyop» ptree_tyop_v parserProg_env_46 -/
def parserProg_env_47 : sem_env v := write (implode (lit "ptree_tyop")) ptree_tyop_v parserProg_env_46

/- HOL4: desttyvarpt_v =
  Closure (merge_env parserProg_env_47 (merge_env lexerProg_env_24 init_env)) «v22»
    (Mat (Var (Short «v22»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v19»],
         Mat (Var (Short «v19»))
           [(Pcon NONE [Pvar «v18»; Pvar «v17»],
             Mat (Var (Short «v18»))
               [(Pcon (SOME (Short «Tok»)) [Pvar «v15»],
                 Mat (Var (Short «v15»))
                   [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
                     Con (SOME (Short «Some»)) [Var (Short «v8»)]);
                    (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
                     Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]);
                (Pcon (SOME (Short «Nt»)) [Pvar «v16»],Con (SOME (Short «None»)) [])])]);
        (Pcon (SOME (Short «Nd»)) [Pvar «v21»; Pvar «v20»],Con (SOME (Short «None»)) [])]) -/
def desttyvarpt_v : v :=
  Closure (merge_env parserProg_env_47 (merge_env lexerProg_env_24 init_env)) (implode (lit "v22"))
    (Mat (Ident («namespace».Short (implode (lit "v22"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v19"))],
          Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "Tok")))) [Pvar (implode (lit "v15"))],
                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Whitespacet")))))
                              [Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Newlinet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Lexerrort")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Hasht")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Lpart")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Rpart")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Start")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Commat")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Arrowt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Dotst")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Colont")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Sealt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Semicolont")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Equalst")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Darrowt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Lbrackt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Rbrackt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Underbart")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Lbracet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Bart")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Rbracet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Andt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Andalsot")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Ast")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Caset")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Datatypet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Elset")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Endt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Eqtypet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Exceptiont")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Fnt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Funt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Handlet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Ift")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Int")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Includet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Lett")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Localt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Oft")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Opt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Opent")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Orelset")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Raiset")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Rect")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Sharingt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Sigt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Signaturet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Structt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Structuret")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Thent")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Typet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Valt")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Wheret")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Whilet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Witht")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Withtypet")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Intt")))))
                              [Pvar (implode (lit "v2"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Hexintt")))))
                              [Pvar (implode (lit "v3"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Wordt")))))
                              [Pvar (implode (lit "v4"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Realt")))))
                              [Pvar (implode (lit "v5"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Stringt")))))
                              [Pvar (implode (lit "v6"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Chart")))))
                              [Pvar (implode (lit "v7"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Tyvart")))))
                              [Pvar (implode (lit "v8"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v8")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Alphat")))))
                              [Pvar (implode (lit "v9"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Symbolt")))))
                              [Pvar (implode (lit "v10"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Longidt")))))
                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Ffit")))))
                              [Pvar (implode (lit "v13"))],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "lexerProg"))
                                  («namespace».Short (implode (lit "Replidt")))))
                              [Pvar (implode (lit "v14"))],
                            Con (some («namespace».Short (implode (lit "None")))) [])]),
                    (Pcon (some («namespace».Short (implode (lit "Nt")))) [Pvar (implode (lit "v16"))],
                      Con (some («namespace».Short (implode (lit "None")))) [])])]),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_48 = write «desttyvarpt» desttyvarpt_v parserProg_env_47 -/
def parserProg_env_48 : sem_env v := write (implode (lit "desttyvarpt")) desttyvarpt_v parserProg_env_47

/- HOL4: ptree_ptype_v =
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
    «ptree_ptype» -/
def ptree_ptype_v : v :=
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
    (implode (lit "ptree_ptype"))

/- HOL4: ptree_type_v =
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
    «ptree_type» -/
def ptree_type_v : v :=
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
    (implode (lit "ptree_type"))

end parserProg
