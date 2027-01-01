import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg3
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

/- HOL4: depat_v =
  Closure (merge_env parserProg_env_52 (merge_env lexerProg_env_24 init_env)) «v10»
    (Fun «v11»
       (Mat (Var (Short «v10»))
          [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE [Con (SOME (Long «Ast» (Short «Pany»))) []; Var (Short «v11»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],Con NONE [Var (Short «v1»); Var (Short «v11»)]);
           (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE [Con (SOME (Long «Ast» (Short «Plit»))) [Var (Short «v2»)]; Var (Short «v11»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Con (SOME (Long «Ast» (Short «Pcon»))) [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v11»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE [Con (SOME (Long «Ast» (Short «Pref»))) [Var (Short «v5»)]; Var (Short «v11»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Con (SOME (Long «Ast» (Short «Pas»))) [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v11»)];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
            Con NONE
              [Lit (StrLit «»);
               Con (SOME (Long «Ast» (Short «Mat»)))
                 [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «»)]];
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Con (SOME (Long «Ast» (Short «Ptannot»))) [Var (Short «v9»); Var (Short «v8»)];
                        Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]])])) -/
def depat_v : v :=
  Closure (merge_env parserProg_env_52 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Ident («namespace».Short (implode (lit "v10"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany")))))
                              [],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
              [Pvar (implode (lit "v1"))],
            Con none [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
              [Pvar (implode (lit "v2"))],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                              [Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
              [Pvar (implode (lit "v5"))],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                              [Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Con none
              [Lit (StrLit (implode [])),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode []))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v11")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])]))

/- HOL4: parserProg_env_53 = write «depat» depat_v parserProg_env_52 -/
def parserProg_env_53 : sem_env v := write (implode (lit "depat")) depat_v parserProg_env_52

/- HOL4: mkfun_v =
  Closure (merge_env parserProg_env_53 (merge_env lexerProg_env_24 init_env)) «v4»
    (Fun «v3»
       (Mat (App Opapp [App Opapp [Var (Short «depat»); Var (Short «v4»)]; Var (Short «v3»)])
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v2»); Var (Short «v1»)])])) -/
def mkfun_v : v :=
  Closure (merge_env parserProg_env_53 (merge_env lexerProg_env_24 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "depat"))), Ident («namespace».Short (implode (lit "v4")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: parserProg_env_54 = write «mkfun» mkfun_v parserProg_env_53 -/
def parserProg_env_54 : sem_env v := write (implode (lit "mkfun")) mkfun_v parserProg_env_53

/- HOL4: bind_loc_v =
  Closure (merge_env parserProg_env_54 (merge_env lexerProg_env_24 init_env)) «v33»
    (Fun «v34»
       (Mat (Var (Short «v33»))
          [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v1»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Handle»))) [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v4»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v7»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v9»); Var (Short «v8»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v11»); Var (Short «v10»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Log»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)];
               Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «If»))) [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»)];
               Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v19»); Var (Short «v18»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Let»))) [Var (Short «v22»); Var (Short «v21»); Var (Short «v20»)];
               Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Letrec»))) [Var (Short «v24»); Var (Short «v23»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Tannot»))) [Var (Short «v26»); Var (Short «v25»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],
            Con (SOME (Long «Ast» (Short «Lannot»))) [Var (Short «v28»); Var (Short «v27»)]);
           (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v30»); Var (Short «v29»)]; Var (Short «v34»)]);
           (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],
            Con (SOME (Long «Ast» (Short «Lannot»)))
              [Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v32»); Var (Short «v31»)]; Var (Short «v34»)])])) -/
def bind_loc_v : v :=
  Closure (merge_env parserProg_env_54 (merge_env lexerProg_env_24 init_env)) (implode (lit "v33"))
    (Fun (implode (lit "v34"))
      (Mat (Ident («namespace».Short (implode (lit "v33"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
              [Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
              [Pvar (implode (lit "v4"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
              [Pvar (implode (lit "v7"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                    Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v16"))),
                    Ident («namespace».Short (implode (lit "v15")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Ident («namespace».Short (implode (lit "v19"))), Ident («namespace».Short (implode (lit "v18")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Ident («namespace».Short (implode (lit "v22"))), Ident («namespace».Short (implode (lit "v21"))),
                    Ident («namespace».Short (implode (lit "v20")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Ident («namespace».Short (implode (lit "v24"))), Ident («namespace».Short (implode (lit "v23")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Ident («namespace».Short (implode (lit "v26"))), Ident («namespace».Short (implode (lit "v25")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Ident («namespace».Short (implode (lit "v28"))), Ident («namespace».Short (implode (lit "v27")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Ident («namespace».Short (implode (lit "v30"))), Ident («namespace».Short (implode (lit "v29")))],
                Ident («namespace».Short (implode (lit "v34")))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Ident («namespace».Short (implode (lit "v32"))), Ident («namespace».Short (implode (lit "v31")))],
                Ident («namespace».Short (implode (lit "v34")))])]))

/- HOL4: parserProg_env_55 = write «bind_loc» bind_loc_v parserProg_env_54 -/
def parserProg_env_55 : sem_env v := write (implode (lit "bind_loc")) bind_loc_v parserProg_env_54

/- HOL4: to_locs_1_v =
  Closure (merge_env parserProg_env_55 (merge_env lexerProg_env_24 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Locs»)) [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Unknownpt»)) [],Con (SOME (Long «Ast» (Short «Nolocs»))) []);
            (Pcon (SOME (Short «Eofpt»)) [],Con (SOME (Long «Ast» (Short «Nolocs»))) []);
            (Pcon (SOME (Short «Posn»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «Unknownpt»)) [],Con (SOME (Long «Ast» (Short «Nolocs»))) []);
                (Pcon (SOME (Short «Eofpt»)) [],Con (SOME (Long «Ast» (Short «Nolocs»))) []);
                (Pcon (SOME (Short «Posn»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Long «Ast» (Short «Locs»)))
                   [Con NONE [Var (Short «v4»); Var (Short «v3»)]; Con NONE [Var (Short «v2»); Var (Short «v1»)]])])])]) -/
def to_locs_1_v : v :=
  Closure (merge_env parserProg_env_55 (merge_env lexerProg_env_24 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Locs")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) []),
              (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) []),
              (Pcon (some («namespace».Short (implode (lit "Posn"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                        []),
                    (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                        []),
                    (Pcon (some («namespace».Short (implode (lit "Posn"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Locs")))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]])])])])

/- HOL4: parserProg_env_56 = write «to_locs_1» to_locs_1_v parserProg_env_55 -/
def parserProg_env_56 : sem_env v := write (implode (lit "to_locs_1")) to_locs_1_v parserProg_env_55

/- HOL4: ptree_pbaselist1_v =
  Recclosure (merge_env parserProg_env_56 (merge_env lexerProg_env_24 init_env))
    [(«ptree_pbaselist1»,«v13»,
      Mat (Var (Short «v13»))
        [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
         (Pcon (SOME (Short «Nd»)) [Pvar «v12»; Pvar «v11»],
          If
            (App (Arith Not BoolT)
               [App Equality
                  [App Opapp [Var (Short «fst»); Var (Short «v12»)];
                   Con (SOME (Short «Inl»)) [Con (SOME (Short «Npbaselist1»)) []]]]) (Con (SOME (Short «None»)) [])
            (Mat (Var (Short «v11»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                 Mat (Var (Short «v9»))
                   [(Pcon (SOME (Short «[]»)) [],
                     App Opapp
                       [App Opapp
                          [Var (Long «Option» (Short «map»));
                           Fun «v2» (Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []])];
                        App Opapp
                          [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []]; Var (Short «v10»)]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                     Mat (Var (Short «v7»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Long «Option» (Short «map2»));
                                  Fun «v4» (Fun «v3» (Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]))];
                               App Opapp
                                 [App Opapp [Var (Short «ptree_pattern»); Con (SOME (Short «Npbase»)) []];
                                  Var (Short «v10»)]]; App Opapp [Var (Short «ptree_pbaselist1»); Var (Short «v8»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])])])]))])]
    «ptree_pbaselist1» -/
def ptree_pbaselist1_v : v :=
  Recclosure (merge_env parserProg_env_56 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "ptree_pbaselist1"), implode (lit "v13"),
        Mat (Ident («namespace».Short (implode (lit "v13"))))
          [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Nd"))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              If
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v12")))],
                        Con (some («namespace».Short (implode (lit "Inl"))))
                          [Con (some («namespace».Short (implode (lit "Npbaselist1")))) []]]])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Mat (Ident («namespace».Short (implode (lit "v11"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      Mat (Ident («namespace».Short (implode (lit "v9"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Option"))
                                        («namespace».Short (implode (lit "map")))),
                                    Fun (implode (lit "v2"))
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []])],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                        Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                    Ident («namespace».Short (implode (lit "v10")))]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "Option"))
                                                  («namespace».Short (implode (lit "map2")))),
                                              Fun (implode (lit "v4"))
                                                (Fun (implode (lit "v3"))
                                                  (Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                      Ident («namespace».Short (implode (lit "v3")))]))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "ptree_pattern"))),
                                                  Con (some («namespace».Short (implode (lit "Npbase")))) []],
                                              Ident («namespace».Short (implode (lit "v10")))]],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "ptree_pbaselist1"))),
                                          Ident («namespace».Short (implode (lit "v8")))]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Con (some («namespace».Short (implode (lit "None")))) [])])])]))])]
    (implode (lit "ptree_pbaselist1"))

/- HOL4: parserProg_env_57 = write «ptree_pbaselist1» ptree_pbaselist1_v parserProg_env_56 -/
def parserProg_env_57 : sem_env v :=
  write (implode (lit "ptree_pbaselist1")) ptree_pbaselist1_v parserProg_env_56

end parserProg
