import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg19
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

/- HOL4: parserProg_env_119 = write «peg_cml_rules» peg_cml_rules_v parserProg_env_118 -/
def parserProg_env_119 : sem_env v := write (implode (lit "peg_cml_rules")) peg_cml_rules_v parserProg_env_118

/- HOL4: destresult_v =
  Closure (merge_env parserProg_env_119 (merge_env lexerProg_env_24 init_env)) «v23»
    (Mat (Var (Short «v23»))
       [(Pcon (SOME (Short «Ev»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Failure_1»))
           [Var (Short «unknown_loc»);
            Con (SOME (Short «::»))
              [Lit (Char #"S");
               Con (SOME (Short «::»))
                 [Lit (Char #"o");
                  Con (SOME (Short «::»))
                    [Lit (Char #"m");
                     Con (SOME (Short «::»))
                       [Lit (Char #"e");
                        Con (SOME (Short «::»))
                          [Lit (Char #"t");
                           Con (SOME (Short «::»))
                             [Lit (Char #"h");
                              Con (SOME (Short «::»))
                                [Lit (Char #"i");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"n");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"g");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #" ");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"c");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"a");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"t");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"a");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"s");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"t");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"r");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"o");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"p");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"h");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"i");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #"c");
                                                                              Con (SOME (Short «::»))
                                                                                [Lit (Char #" ");
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Char #"h");
                                                                                    Con (SOME (Short «::»))
                                                                                      [Lit (Char #"a");
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit (Char #"p");
                                                                                          Con (SOME (Short «::»))
                                                                                            [Lit (Char #"p");
                                                                                             Con (SOME (Short «::»))
                                                                                               [Lit (Char #"e");
                                                                                                Con (SOME (Short «::»))
                                                                                                  [Lit (Char #"n");
                                                                                                   Con
                                                                                                     (SOME (Short «::»))
                                                                                                     [Lit (Char #"e");
                                                                                                      Con
                                                                                                        (SOME
                                                                                                           (Short «::»))
                                                                                                        [Lit (Char #"d");
                                                                                                         Con
                                                                                                           (SOME
                                                                                                              (Short
                                                                                                                 «[]»))
                                                                                                           []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]);
        (Pcon (SOME (Short «Ap»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
         Con (SOME (Short «Failure_1»))
           [Var (Short «unknown_loc»);
            Con (SOME (Short «::»))
              [Lit (Char #"S");
               Con (SOME (Short «::»))
                 [Lit (Char #"o");
                  Con (SOME (Short «::»))
                    [Lit (Char #"m");
                     Con (SOME (Short «::»))
                       [Lit (Char #"e");
                        Con (SOME (Short «::»))
                          [Lit (Char #"t");
                           Con (SOME (Short «::»))
                             [Lit (Char #"h");
                              Con (SOME (Short «::»))
                                [Lit (Char #"i");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"n");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"g");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #" ");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"c");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"a");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"t");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"a");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"s");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"t");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"r");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"o");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"p");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"h");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"i");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #"c");
                                                                              Con (SOME (Short «::»))
                                                                                [Lit (Char #" ");
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Char #"h");
                                                                                    Con (SOME (Short «::»))
                                                                                      [Lit (Char #"a");
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit (Char #"p");
                                                                                          Con (SOME (Short «::»))
                                                                                            [Lit (Char #"p");
                                                                                             Con (SOME (Short «::»))
                                                                                               [Lit (Char #"e");
                                                                                                Con (SOME (Short «::»))
                                                                                                  [Lit (Char #"n");
                                                                                                   Con
                                                                                                     (SOME (Short «::»))
                                                                                                     [Lit (Char #"e");
                                                                                                      Con
                                                                                                        (SOME
                                                                                                           (Short «::»))
                                                                                                        [Lit (Char #"d");
                                                                                                         Con
                                                                                                           (SOME
                                                                                                              (Short
                                                                                                                 «[]»))
                                                                                                           []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]);
        (Pcon (SOME (Short «Result»)) [Pvar «v22»],
         Mat (Var (Short «v22»))
           [(Pcon (SOME (Short «Success»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»],
             Mat (Var (Short «v19»))
               [(Pcon (SOME (Short «[]»)) [],
                 Con (SOME (Short «Success»)) [Con (SOME (Short «[]»)) []; Var (Short «v18»); Var (Short «v17»)]);
                (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                 Mat (Var (Short «v16»))
                   [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                     Con (SOME (Short «Failure_1»))
                       [Var (Short «v13»);
                        Con (SOME (Short «::»))
                          [Lit (Char #"E");
                           Con (SOME (Short «::»))
                             [Lit (Char #"x");
                              Con (SOME (Short «::»))
                                [Lit (Char #"p");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"e");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"c");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #"t");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"e");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"d");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #" ");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"t");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"o");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #" ");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"b");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"e");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #" ");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"a");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"t");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #" ");
                                                                              Con (SOME (Short «::»))
                                                                                [Lit (Char #"E");
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Char #"O");
                                                                                    Con (SOME (Short «::»))
                                                                                      [Lit (Char #"F");
                                                                                       Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]])])]);
            (Pcon (SOME (Short «Failure_1»)) [Pvar «v21»; Pvar «v20»],
             Con (SOME (Short «Failure_1»)) [Var (Short «v21»); Var (Short «v20»)])]);
        (Pcon (SOME (Short «Looped»)) [],
         Con (SOME (Short «Failure_1»))
           [Var (Short «unknown_loc»);
            Con (SOME (Short «::»))
              [Lit (Char #"S");
               Con (SOME (Short «::»))
                 [Lit (Char #"o");
                  Con (SOME (Short «::»))
                    [Lit (Char #"m");
                     Con (SOME (Short «::»))
                       [Lit (Char #"e");
                        Con (SOME (Short «::»))
                          [Lit (Char #"t");
                           Con (SOME (Short «::»))
                             [Lit (Char #"h");
                              Con (SOME (Short «::»))
                                [Lit (Char #"i");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #"n");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"g");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #" ");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"c");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"a");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"t");
                                                   Con (SOME (Short «::»))
                                                     [Lit (Char #"a");
                                                      Con (SOME (Short «::»))
                                                        [Lit (Char #"s");
                                                         Con (SOME (Short «::»))
                                                           [Lit (Char #"t");
                                                            Con (SOME (Short «::»))
                                                              [Lit (Char #"r");
                                                               Con (SOME (Short «::»))
                                                                 [Lit (Char #"o");
                                                                  Con (SOME (Short «::»))
                                                                    [Lit (Char #"p");
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Char #"h");
                                                                        Con (SOME (Short «::»))
                                                                          [Lit (Char #"i");
                                                                           Con (SOME (Short «::»))
                                                                             [Lit (Char #"c");
                                                                              Con (SOME (Short «::»))
                                                                                [Lit (Char #" ");
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Char #"h");
                                                                                    Con (SOME (Short «::»))
                                                                                      [Lit (Char #"a");
                                                                                       Con (SOME (Short «::»))
                                                                                         [Lit (Char #"p");
                                                                                          Con (SOME (Short «::»))
                                                                                            [Lit (Char #"p");
                                                                                             Con (SOME (Short «::»))
                                                                                               [Lit (Char #"e");
                                                                                                Con (SOME (Short «::»))
                                                                                                  [Lit (Char #"n");
                                                                                                   Con
                                                                                                     (SOME (Short «::»))
                                                                                                     [Lit (Char #"e");
                                                                                                      Con
                                                                                                        (SOME
                                                                                                           (Short «::»))
                                                                                                        [Lit (Char #"d");
                                                                                                         Con
                                                                                                           (SOME
                                                                                                              (Short
                                                                                                                 «[]»))
                                                                                                           []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])]) -/
def destresult_v : v :=
  Closure (merge_env parserProg_env_119 (merge_env lexerProg_env_24 init_env)) (implode (lit "v23"))
    (Mat (Ident («namespace».Short (implode (lit "v23"))))
      [(Pcon (some («namespace».Short (implode (lit "Ev"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Failure_1"))))
            [Ident («namespace».Short (implode (lit "unknown_loc"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 83)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 111)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 109)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 101)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 116)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 104)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 105)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 110)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 103)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 32)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 99)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 116)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 97)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 115)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 116)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 114)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 111)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 112)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 104)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 105)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 99)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 32)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    104)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        97)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            112)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                112)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    101)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        110)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Lit
                                                                                                                                        (ast.Char
                                                                                                                                          (CHR
                                                                                                                                            101)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Lit
                                                                                                                                            (ast.Char
                                                                                                                                              (CHR
                                                                                                                                                100)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "[]"))))
                                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Ap"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "Failure_1"))))
            [Ident («namespace».Short (implode (lit "unknown_loc"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 83)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 111)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 109)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 101)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 116)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 104)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 105)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 110)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 103)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 32)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 99)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 116)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 97)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 115)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 116)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 114)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 111)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 112)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 104)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 105)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 99)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 32)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    104)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        97)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            112)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                112)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    101)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        110)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Lit
                                                                                                                                        (ast.Char
                                                                                                                                          (CHR
                                                                                                                                            101)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Lit
                                                                                                                                            (ast.Char
                                                                                                                                              (CHR
                                                                                                                                                100)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "[]"))))
                                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Result")))) [Pvar (implode (lit "v22"))],
          Mat (Ident («namespace».Short (implode (lit "v22"))))
            [(Pcon (some («namespace».Short (implode (lit "Success"))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Mat (Ident («namespace».Short (implode (lit "v19"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Success"))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v18"))),
                          Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Mat (Ident («namespace».Short (implode (lit "v16"))))
                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                            Con (some («namespace».Short (implode (lit "Failure_1"))))
                              [Ident («namespace».Short (implode (lit "v13"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 69)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 120)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 112)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 101)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 99)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 116)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 101)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 100)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 32)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 116)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 111)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 32)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 98)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 101)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 32)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 97)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 116)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 32)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  69)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (ast.Char
                                                                                                                    (CHR
                                                                                                                      79)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (ast.Char
                                                                                                                        (CHR
                                                                                                                          70)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "[]"))))
                                                                                                                      []]]]]]]]]]]]]]]]]]]]]]])])]),
              (Pcon (some («namespace».Short (implode (lit "Failure_1"))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Con (some («namespace».Short (implode (lit "Failure_1"))))
                  [Ident («namespace».Short (implode (lit "v21"))), Ident («namespace».Short (implode (lit "v20")))])]),
        (Pcon (some («namespace».Short (implode (lit "Looped")))) [],
          Con (some («namespace».Short (implode (lit "Failure_1"))))
            [Ident («namespace».Short (implode (lit "unknown_loc"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (ast.Char (CHR 83)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (ast.Char (CHR 111)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (ast.Char (CHR 109)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 101)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 116)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 104)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 105)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 110)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 103)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 32)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 99)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 97)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 116)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 97)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 115)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 116)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 114)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 111)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 112)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 104)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 105)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 99)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR 32)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    104)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        97)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            112)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                112)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    101)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        110)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Lit
                                                                                                                                        (ast.Char
                                                                                                                                          (CHR
                                                                                                                                            101)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Lit
                                                                                                                                            (ast.Char
                                                                                                                                              (CHR
                                                                                                                                                100)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "[]"))))
                                                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])])

/- HOL4: parserProg_env_120 = write «destresult» destresult_v parserProg_env_119 -/
def parserProg_env_120 : sem_env v := write (implode (lit "destresult")) destresult_v parserProg_env_119

/- HOL4: optmax_v =
  Closure (merge_env parserProg_env_120 (merge_env lexerProg_env_24 init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «None»)) [],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])]);
              (Pcon (SOME (Short «Some»)) [Pvar «v3»],
               Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
                  (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                   Con (SOME (Short «Some»))
                     [App Opapp [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»)]])])]))) -/
def optmax_v : v :=
  Closure (merge_env parserProg_env_120 (merge_env lexerProg_env_24 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v1")))])]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v3")))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]])])])))

/- HOL4: parserProg_env_121 = write «optmax» optmax_v parserProg_env_120 -/
def parserProg_env_121 : sem_env v := write (implode (lit "optmax")) optmax_v parserProg_env_120

/- HOL4: locsle_v =
  Closure (merge_env parserProg_env_121 (merge_env lexerProg_env_24 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Locs»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «Locs»)) [Pvar «v2»; Pvar «v1»],
                App Opapp [App Opapp [Var (Short «location_locnle»); Var (Short «v4»)]; Var (Short «v2»)])])])) -/
def locsle_v : v :=
  Closure (merge_env parserProg_env_121 (merge_env lexerProg_env_24 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Locs")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "Locs"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "location_locnle"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v2")))])])]))

/- HOL4: parserProg_env_122 = write «locsle» locsle_v parserProg_env_121 -/
def parserProg_env_122 : sem_env v := write (implode (lit "locsle")) locsle_v parserProg_env_121

/- HOL4: maxerr_v =
  Closure (merge_env parserProg_env_122 (merge_env lexerProg_env_24 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                If (App Opapp [App Opapp [Var (Short «locsle»); Var (Short «v4»)]; Var (Short «v2»)])
                  (Con NONE [Var (Short «v2»); Var (Short «v1»)]) (Con NONE [Var (Short «v4»); Var (Short «v3»)]))])])) -/
def maxerr_v : v :=
  Closure (merge_env parserProg_env_122 (merge_env lexerProg_env_24 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "locsle"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v2")))])
                    (Con none
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])
                    (Con none
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Ident («namespace».Short (implode (lit "v3")))]))])]))

/- HOL4: parserProg_env_123 = write «maxerr» maxerr_v parserProg_env_122 -/
def parserProg_env_123 : sem_env v := write (implode (lit "maxerr")) maxerr_v parserProg_env_122

/- HOL4: sloc_v =
  Closure (merge_env parserProg_env_123 (merge_env lexerProg_env_24 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],
         Con (SOME (Short «Locs»)) [Con (SOME (Short «Eofpt»)) []; Con (SOME (Short «Eofpt»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App Opapp [Var (Short «snd»); Var (Short «v2»)])]) -/
def sloc_v : v :=
  Closure (merge_env parserProg_env_123 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "Locs"))))
            [Con (some («namespace».Short (implode (lit "Eofpt")))) [],
              Con (some («namespace».Short (implode (lit "Eofpt")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Opapp [Ident («namespace».Short (implode (lit "snd"))), Ident («namespace».Short (implode (lit "v2")))])])

/- HOL4: parserProg_env_124 = write «sloc» sloc_v parserProg_env_123 -/
def parserProg_env_124 : sem_env v := write (implode (lit "sloc")) sloc_v parserProg_env_123

/- HOL4: poplist_aux_v =
  Recclosure (merge_env parserProg_env_124 (merge_env lexerProg_env_24 init_env))
    [(«poplist_aux»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v4»); Var (Short «v2»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «poplist_aux»); Con (SOME (Short «::»)) [Var (Short «v1»); Var (Short «v4»)]];
                    Var (Short «v2»)])])]))] «poplist_aux» -/
def poplist_aux_v : v :=
  Recclosure (merge_env parserProg_env_124 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "poplist_aux"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v2")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "poplist_aux"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Ident («namespace».Short (implode (lit "v2")))])])]))]
    (implode (lit "poplist_aux"))

/- HOL4: parserProg_env_125 = write «poplist_aux» poplist_aux_v parserProg_env_124 -/
def parserProg_env_125 : sem_env v := write (implode (lit "poplist_aux")) poplist_aux_v parserProg_env_124

/- HOL4: poplistval_v =
  Closure (merge_env parserProg_env_125 (merge_env lexerProg_env_24 init_env)) «v4»
    (Fun «v5»
       (Let (SOME «v3»)
          (App Opapp [App Opapp [Var (Short «poplist_aux»); Con (SOME (Short «[]»)) []]; Var (Short «v5»)])
          (Mat (Var (Short «v3»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Con (SOME (Short «::»))
                 [Con (SOME (Short «Some»)) [App Opapp [Var (Short «v4»); Var (Short «v2»)]]; Var (Short «v1»)])]))) -/
def poplistval_v : v :=
  Closure (merge_env parserProg_env_125 (merge_env lexerProg_env_24 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Let (some (implode (lit "v3")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "poplist_aux"))),
                Con (some («namespace».Short (implode (lit "[]")))) []],
            Ident («namespace».Short (implode (lit "v5")))])
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Some"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v2")))]],
                  Ident («namespace».Short (implode (lit "v1")))])])))

/- HOL4: parserProg_env_126 = write «poplistval» poplistval_v parserProg_env_125 -/
def parserProg_env_126 : sem_env v := write (implode (lit "poplistval")) poplistval_v parserProg_env_125

/- HOL4: cml_parse_ntopleveldecs_v =
  Closure (merge_env parserProg_env_126 (merge_env lexerProg_env_24 init_env)) «v113»
    (App Opapp
       [Var (Short «destresult»);
        Mat
          (App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «owhile»);
                    Fun «v14»
                      (Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «Ev»))
                             [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                           App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Short «Ap»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                           App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Short «Result»)) [Pvar «v13»],
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                          (Pcon (SOME (Short «Looped»)) [],
                           App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])];
                 Fun «v111»
                   (Mat (Var (Short «v111»))
                      [(Pcon (SOME (Short «Ev»))
                          [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»],
                        Mat (Var (Short «v48»))
                          [(Pcon (SOME (Short «Empty»)) [Pvar «v15»],
                            Con (SOME (Short «Ap»))
                              [Var (Short «v43»); Var (Short «v47»);
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Some»)) [Var (Short «v15»)]; Var (Short «v46»)]; Var (Short «v45»);
                               Var (Short «v44»)]);
                           (Pcon (SOME (Short «Any»)) [Pvar «v19»],
                            Mat (Var (Short «v47»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Let (SOME «v16»)
                                  (Con NONE
                                     [Con (SOME (Short «Locs»))
                                        [Con (SOME (Short «Eofpt»)) []; Con (SOME (Short «Eofpt»)) []];
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"D");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"i");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"d");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"n");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"'");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"t");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #" ");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"e");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"x");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"p");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"e");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"c");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"t");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #" ");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"a");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"n");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #" ");
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Char #"E");
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (Char #"O");
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (Char #"F");
                                                                                                  Con
                                                                                                    (SOME (Short «[]»))
                                                                                                    []]]]]]]]]]]]]]]]]]]]]])
                                  (Con (SOME (Short «Ap»))
                                     [Var (Short «v42»); Var (Short «v47»); Var (Short «v46»);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)]; Var (Short «v45»)];
                                         Con (SOME (Short «Some»)) [Var (Short «v16»)]];
                                      Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v44»)]]));
                               (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                                Con (SOME (Short «Ap»))
                                  [Var (Short «v43»); Var (Short «v17»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Some»)) [App Opapp [Var (Short «v19»); Var (Short «v18»)]];
                                      Var (Short «v46»)]; Var (Short «v45»); Var (Short «v44»)])]);
                           (Pcon (SOME (Short «Tok_1»)) [Pvar «v25»; Pvar «v24»],
                            Mat (Var (Short «v47»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Let (SOME «v20»)
                                  (Con NONE
                                     [Con (SOME (Short «Locs»))
                                        [Con (SOME (Short «Eofpt»)) []; Con (SOME (Short «Eofpt»)) []];
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"F");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"a");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"i");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"l");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"e");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"d");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #" ");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"t");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"o");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #" ");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #"s");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"e");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #" ");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #"e");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"x");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #"p");
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Char #"e");
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (Char #"c");
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (Char #"t");
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit (Char #"e");
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit (Char #"d");
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (Char #" ");
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (Char
                                                                                                                   #"t");
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (Char
                                                                                                                      #"o");
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (Char
                                                                                                                         #"k");
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (Char
                                                                                                                            #"e");
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (Char
                                                                                                                               #"n");
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (Char
                                                                                                                                  #";");
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Lit
                                                                                                                                  (Char
                                                                                                                                     #" ");
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Lit
                                                                                                                                     (Char
                                                                                                                                        #"s");
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Lit
                                                                                                                                        (Char
                                                                                                                                           #"a");
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «::»))
                                                                                                                                        [Lit
                                                                                                                                           (Char
                                                                                                                                              #"w");
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «::»))
                                                                                                                                           [Lit
                                                                                                                                              (Char
                                                                                                                                                 #" ");
                                                                                                                                            Con
                                                                                                                                              (SOME
                                                                                                                                                 (Short
                                                                                                                                                    «::»))
                                                                                                                                              [Lit
                                                                                                                                                 (Char
                                                                                                                                                    #"E");
                                                                                                                                               Con
                                                                                                                                                 (SOME
                                                                                                                                                    (Short
                                                                                                                                                       «::»))
                                                                                                                                                 [Lit
                                                                                                                                                    (Char
                                                                                                                                                       #"O");
                                                                                                                                                  Con
                                                                                                                                                    (SOME
                                                                                                                                                       (Short
                                                                                                                                                          «::»))
                                                                                                                                                    [Lit
                                                                                                                                                       (Char
                                                                                                                                                          #"F");
                                                                                                                                                     Con
                                                                                                                                                       (SOME
                                                                                                                                                          (Short
                                                                                                                                                             «::»))
                                                                                                                                                       [Lit
                                                                                                                                                          (Char
                                                                                                                                                             #" ");
                                                                                                                                                        Con
                                                                                                                                                          (SOME
                                                                                                                                                             (Short
                                                                                                                                                                «::»))
                                                                                                                                                          [Lit
                                                                                                                                                             (Char
                                                                                                                                                                #"i");
                                                                                                                                                           Con
                                                                                                                                                             (SOME
                                                                                                                                                                (Short
                                                                                                                                                                   «::»))
                                                                                                                                                             [Lit
                                                                                                                                                                (Char
                                                                                                                                                                   #"n");
                                                                                                                                                              Con
                                                                                                                                                                (SOME
                                                                                                                                                                   (Short
                                                                                                                                                                      «::»))
                                                                                                                                                                [Lit
                                                                                                                                                                   (Char
                                                                                                                                                                      #"s");
                                                                                                                                                                 Con
                                                                                                                                                                   (SOME
                                                                                                                                                                      (Short
                                                                                                                                                                         «::»))
                                                                                                                                                                   [Lit
                                                                                                                                                                      (Char
                                                                                                                                                                         #"t");
                                                                                                                                                                    Con
                                                                                                                                                                      (SOME
                                                                                                                                                                         (Short
                                                                                                                                                                            «::»))
                                                                                                                                                                      [Lit
                                                                                                                                                                         (Char
                                                                                                                                                                            #"e");
                                                                                                                                                                       Con
                                                                                                                                                                         (SOME
                                                                                                                                                                            (Short
                                                                                                                                                                               «::»))
                                                                                                                                                                         [Lit
                                                                                                                                                                            (Char
                                                                                                                                                                               #"a");
                                                                                                                                                                          Con
                                                                                                                                                                            (SOME
                                                                                                                                                                               (Short
                                                                                                                                                                                  «::»))
                                                                                                                                                                            [Lit
                                                                                                                                                                               (Char
                                                                                                                                                                                  #"d");
                                                                                                                                                                             Con
                                                                                                                                                                               (SOME
                                                                                                                                                                                  (Short
                                                                                                                                                                                     «[]»))
                                                                                                                                                                               []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
                                  (Con (SOME (Short «Ap»))
                                     [Var (Short «v42»); Var (Short «v47»); Var (Short «v46»);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)]; Var (Short «v45»)];
                                         Con (SOME (Short «Some»)) [Var (Short «v20»)]];
                                      Con (SOME (Short «::»)) [Var (Short «v20»); Var (Short «v44»)]]));
                               (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
                                If (App Opapp [Var (Short «v25»); App Opapp [Var (Short «fst»); Var (Short «v23»)]])
                                  (Con (SOME (Short «Ap»))
                                     [Var (Short «v43»); Var (Short «v22»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Some»)) [App Opapp [Var (Short «v24»); Var (Short «v23»)]];
                                         Var (Short «v46»)]; Var (Short «v45»); Var (Short «v44»)])
                                  (Let (SOME «v21»)
                                     (Con NONE
                                        [App Opapp [Var (Short «sloc»); Var (Short «v47»)];
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"F");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #"a");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"i");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"l");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"e");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"d");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #" ");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"t");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"o");
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Char #" ");
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Char #"s");
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Char #"e");
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Char #"e");
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Char #" ");
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Char #"e");
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Char #"x");
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Char #"p");
                                                                                            Con (SOME (Short «::»))
                                                                                              [Lit (Char #"e");
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Lit (Char #"c");
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Lit (Char #"t");
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Lit (Char #"e");
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Lit
                                                                                                             (Char #"d");
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Lit
                                                                                                                (Char
                                                                                                                   #" ");
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Lit
                                                                                                                   (Char
                                                                                                                      #"t");
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Lit
                                                                                                                      (Char
                                                                                                                         #"o");
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Lit
                                                                                                                         (Char
                                                                                                                            #"k");
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [Lit
                                                                                                                            (Char
                                                                                                                               #"e");
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Lit
                                                                                                                               (Char
                                                                                                                                  #"n");
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «[]»))
                                                                                                                               []]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
                                     (Con (SOME (Short «Ap»))
                                        [Var (Short «v42»); Var (Short «v47»); Var (Short «v46»);
                                         App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)];
                                               Var (Short «v45»)]; Con (SOME (Short «Some»)) [Var (Short «v21»)]];
                                         Con (SOME (Short «::»)) [Var (Short «v21»); Var (Short «v44»)]])))]);
                           (Pcon (SOME (Short «Nt_1»)) [Pvar «v27»; Pvar «v26»],
                            App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «peg_cml_rules»); Var (Short «v27»)];
                                                 Var (Short «v42»)]; Var (Short «v43»)]; Var (Short «v26»)];
                                        Var (Short «v44»)]; Var (Short «v45»)]; Var (Short «v46»)]; Var (Short «v47»)]);
                           (Pcon (SOME (Short «Seq_2»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v30»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»);
                               Var (Short «v44»);
                               Con (SOME (Short «Restoreeo»))
                                 [Var (Short «v45»);
                                  Con (SOME (Short «Ksym»))
                                    [Var (Short «v29»);
                                     Con (SOME (Short «Appf2»)) [Var (Short «v28»); Var (Short «v43»)];
                                     Con (SOME (Short «Cmpeo»))
                                       [Var (Short «v45»);
                                        Con (SOME (Short «Returnto»))
                                          [Var (Short «v47»); Var (Short «v46»); Var (Short «v42»)]]]];
                               Var (Short «v42»)]);
                           (Pcon (SOME (Short «Choice»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v35»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»);
                               Var (Short «v44»);
                               Con (SOME (Short «Appf1»))
                                 [App Opapp
                                    [App Opapp [Var (Short «o»); Var (Short «v33»)];
                                     Fun «v31» (Con (SOME (Short «Inl»)) [Var (Short «v31»)])]; Var (Short «v43»)];
                               Con (SOME (Short «Returnto»))
                                 [Var (Short «v47»); Var (Short «v46»);
                                  Con (SOME (Short «Ksym»))
                                    [Var (Short «v34»);
                                     Con (SOME (Short «Droperr»))
                                       [Con (SOME (Short «Appf1»))
                                          [App Opapp
                                             [App Opapp [Var (Short «o»); Var (Short «v33»)];
                                              Fun «v32» (Con (SOME (Short «Inr»)) [Var (Short «v32»)])];
                                           Var (Short «v43»)]]; Con (SOME (Short «Cmperrs»)) [Var (Short «v42»)]]]]);
                           (Pcon (SOME (Short «Rpt»)) [Pvar «v37»; Pvar «v36»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v37»); Var (Short «v47»);
                               Con (SOME (Short «::»)) [Con (SOME (Short «None»)) []; Var (Short «v46»)];
                               Var (Short «v45»); Var (Short «v44»);
                               Con (SOME (Short «Restoreeo»))
                                 [Var (Short «v45»);
                                  Con (SOME (Short «Listsym»)) [Var (Short «v37»); Var (Short «v36»); Var (Short «v43»)]];
                               Con (SOME (Short «Poplist»)) [Var (Short «v36»); Var (Short «v43»)]]);
                           (Pcon (SOME (Short «Not»)) [Pvar «v39»; Pvar «v38»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v39»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»);
                               Var (Short «v44»);
                               Con (SOME (Short «Restoreeo»))
                                 [Var (Short «v45»);
                                  Con (SOME (Short «Returnto»))
                                    [Var (Short «v47»); Var (Short «v46»);
                                     Con (SOME (Short «Adderr»))
                                       [App Opapp [Var (Short «sloc»); Var (Short «v47»)];
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"N");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"o");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"t");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #" ");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"c");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"o");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"m");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"b");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"i");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"n");
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (Char #"a");
                                                                         Con (SOME (Short «::»))
                                                                           [Lit (Char #"t");
                                                                            Con (SOME (Short «::»))
                                                                              [Lit (Char #"o");
                                                                               Con (SOME (Short «::»))
                                                                                 [Lit (Char #"r");
                                                                                  Con (SOME (Short «::»))
                                                                                    [Lit (Char #" ");
                                                                                     Con (SOME (Short «::»))
                                                                                       [Lit (Char #"f");
                                                                                        Con (SOME (Short «::»))
                                                                                          [Lit (Char #"a");
                                                                                           Con (SOME (Short «::»))
                                                                                             [Lit (Char #"i");
                                                                                              Con (SOME (Short «::»))
                                                                                                [Lit (Char #"l");
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [Lit (Char #"e");
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [Lit (Char #"d");
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «[]»))
                                                                                                         []]]]]]]]]]]]]]]]]]]]]];
                                        Var (Short «v42»)]]];
                               Con (SOME (Short «Restoreeo»))
                                 [Var (Short «v45»);
                                  Con (SOME (Short «Returnto»))
                                    [Var (Short «v47»);
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Short «Some»)) [Var (Short «v38»)]; Var (Short «v46»)];
                                     Con (SOME (Short «Droperr»)) [Var (Short «v43»)]]]]);
                           (Pcon (SOME (Short «Error_1»)) [Pvar «v41»],
                            Let (SOME «v40»)
                              (Con NONE [App Opapp [Var (Short «sloc»); Var (Short «v47»)]; Var (Short «v41»)])
                              (Con (SOME (Short «Ap»))
                                 [Var (Short «v42»); Var (Short «v47»); Var (Short «v46»);
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)]; Var (Short «v45»)];
                                     Con (SOME (Short «Some»)) [Var (Short «v40»)]];
                                  Con (SOME (Short «::»)) [Var (Short «v40»); Var (Short «v44»)]]))]);
                       (Pcon (SOME (Short «Ap»)) [Pvar «v109»; Pvar «v108»; Pvar «v107»; Pvar «v106»; Pvar «v105»],
                        Mat (Var (Short «v109»))
                          [(Pcon (SOME (Short «Ksym»)) [Pvar «v51»; Pvar «v50»; Pvar «v49»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v51»); Var (Short «v108»); Var (Short «v107»); Var (Short «v106»);
                               Var (Short «v105»); Var (Short «v50»); Var (Short «v49»)]);
                           (Pcon (SOME (Short «Appf1»)) [Pvar «v56»; Pvar «v55»],
                            Mat (Var (Short «v107»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v54»; Pvar «v53»],
                                Mat (Var (Short «v54»))
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Looped»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v52»],
                                    Con (SOME (Short «Ap»))
                                      [Var (Short «v55»); Var (Short «v108»);
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Some»)) [App Opapp [Var (Short «v56»); Var (Short «v52»)]];
                                          Var (Short «v53»)]; Var (Short «v106»); Var (Short «v105»)])])]);
                           (Pcon (SOME (Short «Appf2»)) [Pvar «v64»; Pvar «v63»],
                            Mat (Var (Short «v107»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v62»; Pvar «v61»],
                                Mat (Var (Short «v61»))
                                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                                   (Pcon (SOME (Short «::»)) [Pvar «v60»; Pvar «v59»],
                                    Mat (Var (Short «v60»))
                                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Looped»)) []);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v58»],
                                        Mat (Var (Short «v62»))
                                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Looped»)) []);
                                           (Pcon (SOME (Short «Some»)) [Pvar «v57»],
                                            Con (SOME (Short «Ap»))
                                              [Var (Short «v63»); Var (Short «v108»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Some»))
                                                    [App Opapp
                                                       [App Opapp [Var (Short «v64»); Var (Short «v58»)];
                                                        Var (Short «v57»)]]; Var (Short «v59»)]; Var (Short «v106»);
                                               Var (Short «v105»)])])])])]);
                           (Pcon (SOME (Short «Droperr»)) [Pvar «v67»],
                            Mat (Var (Short «v105»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v66»; Pvar «v65»],
                                Con (SOME (Short «Ap»))
                                  [Var (Short «v67»); Var (Short «v108»); Var (Short «v107»); Var (Short «v106»);
                                   Var (Short «v65»)])]);
                           (Pcon (SOME (Short «Adderr»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»],
                            Con (SOME (Short «Ap»))
                              [Var (Short «v68»); Var (Short «v108»); Var (Short «v107»);
                               App Opapp
                                 [App Opapp [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)]; Var (Short «v106»)];
                                  Con (SOME (Short «Some»)) [Con NONE [Var (Short «v70»); Var (Short «v69»)]]];
                               Con (SOME (Short «::»))
                                 [Con NONE [Var (Short «v70»); Var (Short «v69»)]; Var (Short «v105»)]]);
                           (Pcon (SOME (Short «Cmperrs»)) [Pvar «v79»],
                            Mat (Var (Short «v105»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v78»; Pvar «v77»],
                                Mat (Var (Short «v77»))
                                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                                   (Pcon (SOME (Short «::»)) [Pvar «v76»; Pvar «v75»],
                                    Mat (Var (Short «v76»))
                                      [(Pcon NONE [Pvar «v74»; Pvar «v73»],
                                        Mat (Var (Short «v78»))
                                          [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                                            Con (SOME (Short «Ap»))
                                              [Var (Short «v79»); Var (Short «v108»); Var (Short «v107»);
                                               Var (Short «v106»);
                                               Con (SOME (Short «::»))
                                                 [If
                                                    (App Opapp
                                                       [App Opapp [Var (Short «locsle»); Var (Short «v74»)];
                                                        Var (Short «v72»)])
                                                    (Con NONE [Var (Short «v72»); Var (Short «v71»)])
                                                    (Con NONE [Var (Short «v74»); Var (Short «v73»)]);
                                                  Var (Short «v75»)]])])])])]);
                           (Pcon (SOME (Short «Cmpeo»)) [Pvar «v85»; Pvar «v84»],
                            Mat (Var (Short «v105»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v83»; Pvar «v82»],
                                Mat (Var (Short «v83»))
                                  [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                                    Con (SOME (Short «Ap»))
                                      [Var (Short «v84»); Var (Short «v108»); Var (Short «v107»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «optmax»); Var (Short «maxerr»)]; Var (Short «v85»)];
                                          Con (SOME (Short «Some»)) [Con NONE [Var (Short «v81»); Var (Short «v80»)]]];
                                       Con (SOME (Short «::»))
                                         [Con NONE [Var (Short «v81»); Var (Short «v80»)]; Var (Short «v82»)]])])]);
                           (Pcon (SOME (Short «Returnto»)) [Pvar «v88»; Pvar «v87»; Pvar «v86»],
                            Con (SOME (Short «Ap»))
                              [Var (Short «v86»); Var (Short «v88»); Var (Short «v87»); Var (Short «v106»);
                               Var (Short «v105»)]);
                           (Pcon (SOME (Short «Restoreeo»)) [Pvar «v90»; Pvar «v89»],
                            Con (SOME (Short «Ap»))
                              [Var (Short «v89»); Var (Short «v108»); Var (Short «v107»); Var (Short «v90»);
                               Var (Short «v105»)]);
                           (Pcon (SOME (Short «Poplist»)) [Pvar «v94»; Pvar «v93»],
                            Mat (Var (Short «v105»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v92»; Pvar «v91»],
                                Con (SOME (Short «Ap»))
                                  [Var (Short «v93»); Var (Short «v108»);
                                   App Opapp
                                     [App Opapp [Var (Short «poplistval»); Var (Short «v94»)]; Var (Short «v107»)];
                                   Var (Short «v106»); Var (Short «v91»)])]);
                           (Pcon (SOME (Short «Listsym»)) [Pvar «v97»; Pvar «v96»; Pvar «v95»],
                            Con (SOME (Short «Ev»))
                              [Var (Short «v97»); Var (Short «v108»); Var (Short «v107»); Var (Short «v106»);
                               Var (Short «v105»);
                               Con (SOME (Short «Restoreeo»))
                                 [Var (Short «v106»);
                                  Con (SOME (Short «Listsym»)) [Var (Short «v97»); Var (Short «v96»); Var (Short «v95»)]];
                               Con (SOME (Short «Poplist»)) [Var (Short «v96»); Var (Short «v95»)]]);
                           (Pcon (SOME (Short «Done»)) [],
                            Mat (Var (Short «v107»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v100»; Pvar «v99»],
                                Mat (Var (Short «v100»))
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Looped»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v98»],
                                    Con (SOME (Short «Result»))
                                      [Con (SOME (Short «Success»))
                                         [Var (Short «v108»); Var (Short «v98»); Var (Short «v106»)]])])]);
                           (Pcon (SOME (Short «Failed»)) [],
                            Mat (Var (Short «v105»))
                              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Looped»)) []);
                               (Pcon (SOME (Short «::»)) [Pvar «v104»; Pvar «v103»],
                                Mat (Var (Short «v104»))
                                  [(Pcon NONE [Pvar «v102»; Pvar «v101»],
                                    Con (SOME (Short «Result»))
                                      [Con (SOME (Short «Failure_1»)) [Var (Short «v102»); Var (Short «v101»)]])])])]);
                       (Pcon (SOME (Short «Result»)) [Pvar «v110»],Con (SOME (Short «Result»)) [Var (Short «v110»)]);
                       (Pcon (SOME (Short «Looped»)) [],Con (SOME (Short «Looped»)) [])])];
              Con (SOME (Short «Ev»))
                [App Opapp [Var (Short «pnt»); Con (SOME (Short «Ntopleveldecs»)) []]; Var (Short «v113»);
                 Con (SOME (Short «[]»)) []; Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) [];
                 Con (SOME (Short «Done»)) []; Con (SOME (Short «Failed»)) []]])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Looped»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v112»],Var (Short «v112»))]]) -/
def cml_parse_ntopleveldecs_v : v :=
  Closure (merge_env parserProg_env_126 (merge_env lexerProg_env_24 init_env)) (implode (lit "v113"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "destresult"))),
        Mat
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "owhile"))),
                      Fun (implode (lit "v14"))
                        (Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon (some («namespace».Short (implode (lit "Ev"))))
                                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                                  Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                                  Pvar (implode (lit "v1"))],
                              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Ap"))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                                  Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Result")))) [Pvar (implode (lit "v13"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Looped")))) [],
                              App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])],
                  Fun (implode (lit "v111"))
                    (Mat (Ident («namespace».Short (implode (lit "v111"))))
                      [(Pcon (some («namespace».Short (implode (lit "Ev"))))
                            [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                              Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
                              Pvar (implode (lit "v42"))],
                          Mat (Ident («namespace».Short (implode (lit "v48"))))
                            [(Pcon (some («namespace».Short (implode (lit "Empty")))) [Pvar (implode (lit "v15"))],
                                Con (some («namespace».Short (implode (lit "Ap"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Ident («namespace».Short (implode (lit "v47"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v15")))],
                                        Ident («namespace».Short (implode (lit "v46")))],
                                    Ident («namespace».Short (implode (lit "v45"))),
                                    Ident («namespace».Short (implode (lit "v44")))]),
                              (Pcon (some («namespace».Short (implode (lit "Any")))) [Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v47"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Let (some (implode (lit "v16")))
                                        (Con none
                                          [Con (some («namespace».Short (implode (lit "Locs"))))
                                              [Con (some («namespace».Short (implode (lit "Eofpt")))) [],
                                                Con (some («namespace».Short (implode (lit "Eofpt")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 68)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 105)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 100)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 110)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 39)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 32)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 120)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 112)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 101)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 99)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 116)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 32)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 97)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  110)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (ast.Char
                                                                                                                    (CHR
                                                                                                                      32)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (ast.Char
                                                                                                                        (CHR
                                                                                                                          69)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (ast.Char
                                                                                                                            (CHR
                                                                                                                              79)),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Lit
                                                                                                                              (ast.Char
                                                                                                                                (CHR
                                                                                                                                  70)),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "[]"))))
                                                                                                                              []]]]]]]]]]]]]]]]]]]]]])
                                        (Con (some («namespace».Short (implode (lit "Ap"))))
                                          [Ident («namespace».Short (implode (lit "v42"))),
                                            Ident («namespace».Short (implode (lit "v47"))),
                                            Ident («namespace».Short (implode (lit "v46"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "optmax"))),
                                                        Ident («namespace».Short (implode (lit "maxerr")))],
                                                    Ident («namespace».Short (implode (lit "v45")))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v16")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v16"))),
                                                Ident («namespace».Short (implode (lit "v44")))]])),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                      Con (some («namespace».Short (implode (lit "Ap"))))
                                        [Ident («namespace».Short (implode (lit "v43"))),
                                          Ident («namespace».Short (implode (lit "v17"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "v19"))),
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              Ident («namespace».Short (implode (lit "v46")))],
                                          Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v44")))])]),
                              (Pcon (some («namespace».Short (implode (lit "Tok_1"))))
                                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                Mat (Ident («namespace».Short (implode (lit "v47"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Let (some (implode (lit "v20")))
                                        (Con none
                                          [Con (some («namespace».Short (implode (lit "Locs"))))
                                              [Con (some («namespace».Short (implode (lit "Eofpt")))) [],
                                                Con (some («namespace».Short (implode (lit "Eofpt")))) []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 70)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 97)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 105)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 108)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 100)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 32)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 116)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 111)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 32)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 115)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 101)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 101)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 32)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 101)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  120)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (ast.Char
                                                                                                                    (CHR
                                                                                                                      112)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (ast.Char
                                                                                                                        (CHR
                                                                                                                          101)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (ast.Char
                                                                                                                            (CHR
                                                                                                                              99)),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Lit
                                                                                                                              (ast.Char
                                                                                                                                (CHR
                                                                                                                                  116)),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [Lit
                                                                                                                                  (ast.Char
                                                                                                                                    (CHR
                                                                                                                                      101)),
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "::"))))
                                                                                                                                  [Lit
                                                                                                                                      (ast.Char
                                                                                                                                        (CHR
                                                                                                                                          100)),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "::"))))
                                                                                                                                      [Lit
                                                                                                                                          (ast.Char
                                                                                                                                            (CHR
                                                                                                                                              32)),
                                                                                                                                        Con
                                                                                                                                          (some
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "::"))))
                                                                                                                                          [Lit
                                                                                                                                              (ast.Char
                                                                                                                                                (CHR
                                                                                                                                                  116)),
                                                                                                                                            Con
                                                                                                                                              (some
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "::"))))
                                                                                                                                              [Lit
                                                                                                                                                  (ast.Char
                                                                                                                                                    (CHR
                                                                                                                                                      111)),
                                                                                                                                                Con
                                                                                                                                                  (some
                                                                                                                                                    («namespace».Short
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "::"))))
                                                                                                                                                  [Lit
                                                                                                                                                      (ast.Char
                                                                                                                                                        (CHR
                                                                                                                                                          107)),
                                                                                                                                                    Con
                                                                                                                                                      (some
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "::"))))
                                                                                                                                                      [Lit
                                                                                                                                                          (ast.Char
                                                                                                                                                            (CHR
                                                                                                                                                              101)),
                                                                                                                                                        Con
                                                                                                                                                          (some
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "::"))))
                                                                                                                                                          [Lit
                                                                                                                                                              (ast.Char
                                                                                                                                                                (CHR
                                                                                                                                                                  110)),
                                                                                                                                                            Con
                                                                                                                                                              (some
                                                                                                                                                                («namespace».Short
                                                                                                                                                                  (implode
                                                                                                                                                                    (lit
                                                                                                                                                                      "::"))))
                                                                                                                                                              [Lit
                                                                                                                                                                  (ast.Char
                                                                                                                                                                    (CHR
                                                                                                                                                                      59)),
                                                                                                                                                                Con
                                                                                                                                                                  (some
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "::"))))
                                                                                                                                                                  [Lit
                                                                                                                                                                      (ast.Char
                                                                                                                                                                        (CHR
                                                                                                                                                                          32)),
                                                                                                                                                                    Con
                                                                                                                                                                      (some
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "::"))))
                                                                                                                                                                      [Lit
                                                                                                                                                                          (ast.Char
                                                                                                                                                                            (CHR
                                                                                                                                                                              115)),
                                                                                                                                                                        Con
                                                                                                                                                                          (some
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "::"))))
                                                                                                                                                                          [Lit
                                                                                                                                                                              (ast.Char
                                                                                                                                                                                (CHR
                                                                                                                                                                                  97)),
                                                                                                                                                                            Con
                                                                                                                                                                              (some
                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                  (implode
                                                                                                                                                                                    (lit
                                                                                                                                                                                      "::"))))
                                                                                                                                                                              [Lit
                                                                                                                                                                                  (ast.Char
                                                                                                                                                                                    (CHR
                                                                                                                                                                                      119)),
                                                                                                                                                                                Con
                                                                                                                                                                                  (some
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "::"))))
                                                                                                                                                                                  [Lit
                                                                                                                                                                                      (ast.Char
                                                                                                                                                                                        (CHR
                                                                                                                                                                                          32)),
                                                                                                                                                                                    Con
                                                                                                                                                                                      (some
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "::"))))
                                                                                                                                                                                      [Lit
                                                                                                                                                                                          (ast.Char
                                                                                                                                                                                            (CHR
                                                                                                                                                                                              69)),
                                                                                                                                                                                        Con
                                                                                                                                                                                          (some
                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                              (implode
                                                                                                                                                                                                (lit
                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                          [Lit
                                                                                                                                                                                              (ast.Char
                                                                                                                                                                                                (CHR
                                                                                                                                                                                                  79)),
                                                                                                                                                                                            Con
                                                                                                                                                                                              (some
                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                  (implode
                                                                                                                                                                                                    (lit
                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                              [Lit
                                                                                                                                                                                                  (ast.Char
                                                                                                                                                                                                    (CHR
                                                                                                                                                                                                      70)),
                                                                                                                                                                                                Con
                                                                                                                                                                                                  (some
                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                      (implode
                                                                                                                                                                                                        (lit
                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                      (ast.Char
                                                                                                                                                                                                        (CHR
                                                                                                                                                                                                          32)),
                                                                                                                                                                                                    Con
                                                                                                                                                                                                      (some
                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                          (implode
                                                                                                                                                                                                            (lit
                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                          (ast.Char
                                                                                                                                                                                                            (CHR
                                                                                                                                                                                                              105)),
                                                                                                                                                                                                        Con
                                                                                                                                                                                                          (some
                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                              (ast.Char
                                                                                                                                                                                                                (CHR
                                                                                                                                                                                                                  110)),
                                                                                                                                                                                                            Con
                                                                                                                                                                                                              (some
                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                  (ast.Char
                                                                                                                                                                                                                    (CHR
                                                                                                                                                                                                                      115)),
                                                                                                                                                                                                                Con
                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                          "::"))))
                                                                                                                                                                                                                  [Lit
                                                                                                                                                                                                                      (ast.Char
                                                                                                                                                                                                                        (CHR
                                                                                                                                                                                                                          116)),
                                                                                                                                                                                                                    Con
                                                                                                                                                                                                                      (some
                                                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                                                          (implode
                                                                                                                                                                                                                            (lit
                                                                                                                                                                                                                              "::"))))
                                                                                                                                                                                                                      [Lit
                                                                                                                                                                                                                          (ast.Char
                                                                                                                                                                                                                            (CHR
                                                                                                                                                                                                                              101)),
                                                                                                                                                                                                                        Con
                                                                                                                                                                                                                          (some
                                                                                                                                                                                                                            («namespace».Short
                                                                                                                                                                                                                              (implode
                                                                                                                                                                                                                                (lit
                                                                                                                                                                                                                                  "::"))))
                                                                                                                                                                                                                          [Lit
                                                                                                                                                                                                                              (ast.Char
                                                                                                                                                                                                                                (CHR
                                                                                                                                                                                                                                  97)),
                                                                                                                                                                                                                            Con
                                                                                                                                                                                                                              (some
                                                                                                                                                                                                                                («namespace».Short
                                                                                                                                                                                                                                  (implode
                                                                                                                                                                                                                                    (lit
                                                                                                                                                                                                                                      "::"))))
                                                                                                                                                                                                                              [Lit
                                                                                                                                                                                                                                  (ast.Char
                                                                                                                                                                                                                                    (CHR
                                                                                                                                                                                                                                      100)),
                                                                                                                                                                                                                                Con
                                                                                                                                                                                                                                  (some
                                                                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                                                                      (implode
                                                                                                                                                                                                                                        (lit
                                                                                                                                                                                                                                          "[]"))))
                                                                                                                                                                                                                                  []]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
                                        (Con (some («namespace».Short (implode (lit "Ap"))))
                                          [Ident («namespace».Short (implode (lit "v42"))),
                                            Ident («namespace».Short (implode (lit "v47"))),
                                            Ident («namespace».Short (implode (lit "v46"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "optmax"))),
                                                        Ident («namespace».Short (implode (lit "maxerr")))],
                                                    Ident («namespace».Short (implode (lit "v45")))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v20")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v20"))),
                                                Ident («namespace».Short (implode (lit "v44")))]])),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                      If
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "v25"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "fst"))),
                                                Ident («namespace».Short (implode (lit "v23")))]])
                                        (Con (some («namespace».Short (implode (lit "Ap"))))
                                          [Ident («namespace».Short (implode (lit "v43"))),
                                            Ident («namespace».Short (implode (lit "v22"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "v24"))),
                                                        Ident («namespace».Short (implode (lit "v23")))]],
                                                Ident («namespace».Short (implode (lit "v46")))],
                                            Ident («namespace».Short (implode (lit "v45"))),
                                            Ident («namespace».Short (implode (lit "v44")))])
                                        (Let (some (implode (lit "v21")))
                                          (Con none
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sloc"))),
                                                  Ident («namespace».Short (implode (lit "v47")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 70)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 97)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 105)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 108)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 101)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 100)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 32)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (ast.Char (CHR 116)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (ast.Char (CHR 111)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (ast.Char (CHR 32)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (ast.Char (CHR 115)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (ast.Char (CHR 101)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (ast.Char
                                                                                                      (CHR 101)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (ast.Char
                                                                                                          (CHR 32)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (ast.Char
                                                                                                              (CHR
                                                                                                                101)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (ast.Char
                                                                                                                  (CHR
                                                                                                                    120)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (ast.Char
                                                                                                                      (CHR
                                                                                                                        112)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (ast.Char
                                                                                                                          (CHR
                                                                                                                            101)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Lit
                                                                                                                            (ast.Char
                                                                                                                              (CHR
                                                                                                                                99)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (ast.Char
                                                                                                                                  (CHR
                                                                                                                                    116)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (ast.Char
                                                                                                                                      (CHR
                                                                                                                                        101)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Lit
                                                                                                                                        (ast.Char
                                                                                                                                          (CHR
                                                                                                                                            100)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Lit
                                                                                                                                            (ast.Char
                                                                                                                                              (CHR
                                                                                                                                                32)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "::"))))
                                                                                                                                            [Lit
                                                                                                                                                (ast.Char
                                                                                                                                                  (CHR
                                                                                                                                                    116)),
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "::"))))
                                                                                                                                                [Lit
                                                                                                                                                    (ast.Char
                                                                                                                                                      (CHR
                                                                                                                                                        111)),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "::"))))
                                                                                                                                                    [Lit
                                                                                                                                                        (ast.Char
                                                                                                                                                          (CHR
                                                                                                                                                            107)),
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "::"))))
                                                                                                                                                        [Lit
                                                                                                                                                            (ast.Char
                                                                                                                                                              (CHR
                                                                                                                                                                101)),
                                                                                                                                                          Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "::"))))
                                                                                                                                                            [Lit
                                                                                                                                                                (ast.Char
                                                                                                                                                                  (CHR
                                                                                                                                                                    110)),
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "[]"))))
                                                                                                                                                                []]]]]]]]]]]]]]]]]]]]]]]]]]]]]])
                                          (Con (some («namespace».Short (implode (lit "Ap"))))
                                            [Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v47"))),
                                              Ident («namespace».Short (implode (lit "v46"))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "optmax"))),
                                                          Ident («namespace».Short (implode (lit "maxerr")))],
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Ident («namespace».Short (implode (lit "v21")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v21"))),
                                                  Ident («namespace».Short (implode (lit "v44")))]])))]),
                              (Pcon (some («namespace».Short (implode (lit "Nt_1"))))
                                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "peg_cml_rules"))),
                                                                Ident («namespace».Short (implode (lit "v27")))],
                                                            Ident («namespace».Short (implode (lit "v42")))],
                                                        Ident («namespace».Short (implode (lit "v43")))],
                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Ident («namespace».Short (implode (lit "v45")))],
                                        Ident («namespace».Short (implode (lit "v46")))],
                                    Ident («namespace».Short (implode (lit "v47")))]),
                              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v30"))),
                                    Ident («namespace».Short (implode (lit "v47"))),
                                    Ident («namespace».Short (implode (lit "v46"))),
                                    Ident («namespace».Short (implode (lit "v45"))),
                                    Ident («namespace».Short (implode (lit "v44"))),
                                    Con (some («namespace».Short (implode (lit "Restoreeo"))))
                                      [Ident («namespace».Short (implode (lit "v45"))),
                                        Con (some («namespace».Short (implode (lit "Ksym"))))
                                          [Ident («namespace».Short (implode (lit "v29"))),
                                            Con (some («namespace».Short (implode (lit "Appf2"))))
                                              [Ident («namespace».Short (implode (lit "v28"))),
                                                Ident («namespace».Short (implode (lit "v43")))],
                                            Con (some («namespace».Short (implode (lit "Cmpeo"))))
                                              [Ident («namespace».Short (implode (lit "v45"))),
                                                Con (some («namespace».Short (implode (lit "Returnto"))))
                                                  [Ident («namespace».Short (implode (lit "v47"))),
                                                    Ident («namespace».Short (implode (lit "v46"))),
                                                    Ident («namespace».Short (implode (lit "v42")))]]]],
                                    Ident («namespace».Short (implode (lit "v42")))]),
                              (Pcon (some («namespace».Short (implode (lit "Choice"))))
                                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v35"))),
                                    Ident («namespace».Short (implode (lit "v47"))),
                                    Ident («namespace».Short (implode (lit "v46"))),
                                    Ident («namespace».Short (implode (lit "v45"))),
                                    Ident («namespace».Short (implode (lit "v44"))),
                                    Con (some («namespace».Short (implode (lit "Appf1"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "o"))),
                                                Ident («namespace».Short (implode (lit "v33")))],
                                            Fun (implode (lit "v31"))
                                              (Con (some («namespace».Short (implode (lit "Inl"))))
                                                [Ident («namespace».Short (implode (lit "v31")))])],
                                        Ident («namespace».Short (implode (lit "v43")))],
                                    Con (some («namespace».Short (implode (lit "Returnto"))))
                                      [Ident («namespace».Short (implode (lit "v47"))),
                                        Ident («namespace».Short (implode (lit "v46"))),
                                        Con (some («namespace».Short (implode (lit "Ksym"))))
                                          [Ident («namespace».Short (implode (lit "v34"))),
                                            Con (some («namespace».Short (implode (lit "Droperr"))))
                                              [Con (some («namespace».Short (implode (lit "Appf1"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "o"))),
                                                            Ident («namespace».Short (implode (lit "v33")))],
                                                        Fun (implode (lit "v32"))
                                                          (Con (some («namespace».Short (implode (lit "Inr"))))
                                                            [Ident («namespace».Short (implode (lit "v32")))])],
                                                    Ident («namespace».Short (implode (lit "v43")))]],
                                            Con (some («namespace».Short (implode (lit "Cmperrs"))))
                                              [Ident («namespace».Short (implode (lit "v42")))]]]]),
                              (Pcon (some («namespace».Short (implode (lit "Rpt"))))
                                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v37"))),
                                    Ident («namespace».Short (implode (lit "v47"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v46")))],
                                    Ident («namespace».Short (implode (lit "v45"))),
                                    Ident («namespace».Short (implode (lit "v44"))),
                                    Con (some («namespace».Short (implode (lit "Restoreeo"))))
                                      [Ident («namespace».Short (implode (lit "v45"))),
                                        Con (some («namespace».Short (implode (lit "Listsym"))))
                                          [Ident («namespace».Short (implode (lit "v37"))),
                                            Ident («namespace».Short (implode (lit "v36"))),
                                            Ident («namespace».Short (implode (lit "v43")))]],
                                    Con (some («namespace».Short (implode (lit "Poplist"))))
                                      [Ident («namespace».Short (implode (lit "v36"))),
                                        Ident («namespace».Short (implode (lit "v43")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Not"))))
                                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v39"))),
                                    Ident («namespace».Short (implode (lit "v47"))),
                                    Ident («namespace».Short (implode (lit "v46"))),
                                    Ident («namespace».Short (implode (lit "v45"))),
                                    Ident («namespace».Short (implode (lit "v44"))),
                                    Con (some («namespace».Short (implode (lit "Restoreeo"))))
                                      [Ident («namespace».Short (implode (lit "v45"))),
                                        Con (some («namespace».Short (implode (lit "Returnto"))))
                                          [Ident («namespace».Short (implode (lit "v47"))),
                                            Ident («namespace».Short (implode (lit "v46"))),
                                            Con (some («namespace».Short (implode (lit "Adderr"))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sloc"))),
                                                    Ident («namespace».Short (implode (lit "v47")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 78)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 111)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 116)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 32)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 99)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 111)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 109)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 98)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 105)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 110)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (ast.Char (CHR 97)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Lit (ast.Char (CHR 116)),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit
                                                                                                      (ast.Char
                                                                                                        (CHR 111)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (ast.Char
                                                                                                            (CHR 114)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "::"))))
                                                                                                          [Lit
                                                                                                              (ast.Char
                                                                                                                (CHR
                                                                                                                  32)),
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "::"))))
                                                                                                              [Lit
                                                                                                                  (ast.Char
                                                                                                                    (CHR
                                                                                                                      102)),
                                                                                                                Con
                                                                                                                  (some
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "::"))))
                                                                                                                  [Lit
                                                                                                                      (ast.Char
                                                                                                                        (CHR
                                                                                                                          97)),
                                                                                                                    Con
                                                                                                                      (some
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "::"))))
                                                                                                                      [Lit
                                                                                                                          (ast.Char
                                                                                                                            (CHR
                                                                                                                              105)),
                                                                                                                        Con
                                                                                                                          (some
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "::"))))
                                                                                                                          [Lit
                                                                                                                              (ast.Char
                                                                                                                                (CHR
                                                                                                                                  108)),
                                                                                                                            Con
                                                                                                                              (some
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "::"))))
                                                                                                                              [Lit
                                                                                                                                  (ast.Char
                                                                                                                                    (CHR
                                                                                                                                      101)),
                                                                                                                                Con
                                                                                                                                  (some
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "::"))))
                                                                                                                                  [Lit
                                                                                                                                      (ast.Char
                                                                                                                                        (CHR
                                                                                                                                          100)),
                                                                                                                                    Con
                                                                                                                                      (some
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "[]"))))
                                                                                                                                      []]]]]]]]]]]]]]]]]]]]]],
                                                Ident («namespace».Short (implode (lit "v42")))]]],
                                    Con (some («namespace».Short (implode (lit "Restoreeo"))))
                                      [Ident («namespace».Short (implode (lit "v45"))),
                                        Con (some («namespace».Short (implode (lit "Returnto"))))
                                          [Ident («namespace».Short (implode (lit "v47"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v38")))],
                                                Ident («namespace».Short (implode (lit "v46")))],
                                            Con (some («namespace».Short (implode (lit "Droperr"))))
                                              [Ident («namespace».Short (implode (lit "v43")))]]]]),
                              (Pcon (some («namespace».Short (implode (lit "Error_1")))) [Pvar (implode (lit "v41"))],
                                Let (some (implode (lit "v40")))
                                  (Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sloc"))),
                                          Ident («namespace».Short (implode (lit "v47")))],
                                      Ident («namespace».Short (implode (lit "v41")))])
                                  (Con (some («namespace».Short (implode (lit "Ap"))))
                                    [Ident («namespace».Short (implode (lit "v42"))),
                                      Ident («namespace».Short (implode (lit "v47"))),
                                      Ident («namespace».Short (implode (lit "v46"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "optmax"))),
                                                  Ident («namespace».Short (implode (lit "maxerr")))],
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v40")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v44")))]]))]),
                        (Pcon (some («namespace».Short (implode (lit "Ap"))))
                            [Pvar (implode (lit "v109")), Pvar (implode (lit "v108")), Pvar (implode (lit "v107")),
                              Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                          Mat (Ident («namespace».Short (implode (lit "v109"))))
                            [(Pcon (some («namespace».Short (implode (lit "Ksym"))))
                                  [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v51"))),
                                    Ident («namespace».Short (implode (lit "v108"))),
                                    Ident («namespace».Short (implode (lit "v107"))),
                                    Ident («namespace».Short (implode (lit "v106"))),
                                    Ident («namespace».Short (implode (lit "v105"))),
                                    Ident («namespace».Short (implode (lit "v50"))),
                                    Ident («namespace».Short (implode (lit "v49")))]),
                              (Pcon (some («namespace».Short (implode (lit "Appf1"))))
                                  [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                Mat (Ident («namespace».Short (implode (lit "v107"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                                      Mat (Ident («namespace».Short (implode (lit "v54"))))
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "Looped")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v52"))],
                                            Con (some («namespace».Short (implode (lit "Ap"))))
                                              [Ident («namespace».Short (implode (lit "v55"))),
                                                Ident («namespace».Short (implode (lit "v108"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "v56"))),
                                                            Ident («namespace».Short (implode (lit "v52")))]],
                                                    Ident («namespace».Short (implode (lit "v53")))],
                                                Ident («namespace».Short (implode (lit "v106"))),
                                                Ident («namespace».Short (implode (lit "v105")))])])]),
                              (Pcon (some («namespace».Short (implode (lit "Appf2"))))
                                  [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                                Mat (Ident («namespace».Short (implode (lit "v107"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                      Mat (Ident («namespace».Short (implode (lit "v61"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Looped")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                            Mat (Ident («namespace».Short (implode (lit "v60"))))
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "Looped")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v58"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v62"))))
                                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "Looped")))) []),
                                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                          [Pvar (implode (lit "v57"))],
                                                        Con (some («namespace».Short (implode (lit "Ap"))))
                                                          [Ident («namespace».Short (implode (lit "v63"))),
                                                            Ident («namespace».Short (implode (lit "v108"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v64"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v58")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v57")))]],
                                                                Ident («namespace».Short (implode (lit "v59")))],
                                                            Ident («namespace».Short (implode (lit "v106"))),
                                                            Ident («namespace».Short (implode (lit "v105")))])])])])]),
                              (Pcon (some («namespace».Short (implode (lit "Droperr")))) [Pvar (implode (lit "v67"))],
                                Mat (Ident («namespace».Short (implode (lit "v105"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                                      Con (some («namespace».Short (implode (lit "Ap"))))
                                        [Ident («namespace».Short (implode (lit "v67"))),
                                          Ident («namespace».Short (implode (lit "v108"))),
                                          Ident («namespace».Short (implode (lit "v107"))),
                                          Ident («namespace».Short (implode (lit "v106"))),
                                          Ident («namespace».Short (implode (lit "v65")))])]),
                              (Pcon (some («namespace».Short (implode (lit "Adderr"))))
                                  [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                Con (some («namespace».Short (implode (lit "Ap"))))
                                  [Ident («namespace».Short (implode (lit "v68"))),
                                    Ident («namespace».Short (implode (lit "v108"))),
                                    Ident («namespace».Short (implode (lit "v107"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "optmax"))),
                                                Ident («namespace».Short (implode (lit "maxerr")))],
                                            Ident («namespace».Short (implode (lit "v106")))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "v70"))),
                                                Ident («namespace».Short (implode (lit "v69")))]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v70"))),
                                            Ident («namespace».Short (implode (lit "v69")))],
                                        Ident («namespace».Short (implode (lit "v105")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Cmperrs")))) [Pvar (implode (lit "v79"))],
                                Mat (Ident («namespace».Short (implode (lit "v105"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                      Mat (Ident («namespace».Short (implode (lit "v77"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Looped")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                            Mat (Ident («namespace».Short (implode (lit "v76"))))
                                              [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                                        Con (some («namespace».Short (implode (lit "Ap"))))
                                                          [Ident («namespace».Short (implode (lit "v79"))),
                                                            Ident («namespace».Short (implode (lit "v108"))),
                                                            Ident («namespace».Short (implode (lit "v107"))),
                                                            Ident («namespace».Short (implode (lit "v106"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [If
                                                                  (App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "locsle"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v74")))],
                                                                      Ident («namespace».Short (implode (lit "v72")))])
                                                                  (Con none
                                                                    [Ident («namespace».Short (implode (lit "v72"))),
                                                                      Ident («namespace».Short (implode (lit "v71")))])
                                                                  (Con none
                                                                    [Ident («namespace».Short (implode (lit "v74"))),
                                                                      Ident («namespace».Short (implode (lit "v73")))]),
                                                                Ident
                                                                  («namespace».Short (implode (lit "v75")))]])])])])]),
                              (Pcon (some («namespace».Short (implode (lit "Cmpeo"))))
                                  [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                Mat (Ident («namespace».Short (implode (lit "v105"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                                      Mat (Ident («namespace».Short (implode (lit "v83"))))
                                        [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                            Con (some («namespace».Short (implode (lit "Ap"))))
                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                Ident («namespace».Short (implode (lit "v108"))),
                                                Ident («namespace».Short (implode (lit "v107"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "optmax"))),
                                                            Ident («namespace».Short (implode (lit "maxerr")))],
                                                        Ident («namespace».Short (implode (lit "v85")))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v81"))),
                                                            Ident («namespace».Short (implode (lit "v80")))]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v81"))),
                                                        Ident («namespace».Short (implode (lit "v80")))],
                                                    Ident («namespace».Short (implode (lit "v82")))]])])]),
                              (Pcon (some («namespace».Short (implode (lit "Returnto"))))
                                  [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                                Con (some («namespace».Short (implode (lit "Ap"))))
                                  [Ident («namespace».Short (implode (lit "v86"))),
                                    Ident («namespace».Short (implode (lit "v88"))),
                                    Ident («namespace».Short (implode (lit "v87"))),
                                    Ident («namespace».Short (implode (lit "v106"))),
                                    Ident («namespace».Short (implode (lit "v105")))]),
                              (Pcon (some («namespace».Short (implode (lit "Restoreeo"))))
                                  [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                Con (some («namespace».Short (implode (lit "Ap"))))
                                  [Ident («namespace».Short (implode (lit "v89"))),
                                    Ident («namespace».Short (implode (lit "v108"))),
                                    Ident («namespace».Short (implode (lit "v107"))),
                                    Ident («namespace».Short (implode (lit "v90"))),
                                    Ident («namespace».Short (implode (lit "v105")))]),
                              (Pcon (some («namespace».Short (implode (lit "Poplist"))))
                                  [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                Mat (Ident («namespace».Short (implode (lit "v105"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                      Con (some («namespace».Short (implode (lit "Ap"))))
                                        [Ident («namespace».Short (implode (lit "v93"))),
                                          Ident («namespace».Short (implode (lit "v108"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "poplistval"))),
                                                  Ident («namespace».Short (implode (lit "v94")))],
                                              Ident («namespace».Short (implode (lit "v107")))],
                                          Ident («namespace».Short (implode (lit "v106"))),
                                          Ident («namespace».Short (implode (lit "v91")))])]),
                              (Pcon (some («namespace».Short (implode (lit "Listsym"))))
                                  [Pvar (implode (lit "v97")), Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                Con (some («namespace».Short (implode (lit "Ev"))))
                                  [Ident («namespace».Short (implode (lit "v97"))),
                                    Ident («namespace».Short (implode (lit "v108"))),
                                    Ident («namespace».Short (implode (lit "v107"))),
                                    Ident («namespace».Short (implode (lit "v106"))),
                                    Ident («namespace».Short (implode (lit "v105"))),
                                    Con (some («namespace».Short (implode (lit "Restoreeo"))))
                                      [Ident («namespace».Short (implode (lit "v106"))),
                                        Con (some («namespace».Short (implode (lit "Listsym"))))
                                          [Ident («namespace».Short (implode (lit "v97"))),
                                            Ident («namespace».Short (implode (lit "v96"))),
                                            Ident («namespace».Short (implode (lit "v95")))]],
                                    Con (some («namespace».Short (implode (lit "Poplist"))))
                                      [Ident («namespace».Short (implode (lit "v96"))),
                                        Ident («namespace».Short (implode (lit "v95")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Done")))) [],
                                Mat (Ident («namespace».Short (implode (lit "v107"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                                      Mat (Ident («namespace».Short (implode (lit "v100"))))
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "Looped")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v98"))],
                                            Con (some («namespace».Short (implode (lit "Result"))))
                                              [Con (some («namespace».Short (implode (lit "Success"))))
                                                  [Ident («namespace».Short (implode (lit "v108"))),
                                                    Ident («namespace».Short (implode (lit "v98"))),
                                                    Ident («namespace».Short (implode (lit "v106")))]])])]),
                              (Pcon (some («namespace».Short (implode (lit "Failed")))) [],
                                Mat (Ident («namespace».Short (implode (lit "v105"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Looped")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                                      Mat (Ident («namespace».Short (implode (lit "v104"))))
                                        [(Pcon none [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                                            Con (some («namespace».Short (implode (lit "Result"))))
                                              [Con (some («namespace».Short (implode (lit "Failure_1"))))
                                                  [Ident («namespace».Short (implode (lit "v102"))),
                                                    Ident («namespace».Short (implode (lit "v101")))]])])])]),
                        (Pcon (some («namespace».Short (implode (lit "Result")))) [Pvar (implode (lit "v110"))],
                          Con (some («namespace».Short (implode (lit "Result"))))
                            [Ident («namespace».Short (implode (lit "v110")))]),
                        (Pcon (some («namespace».Short (implode (lit "Looped")))) [],
                          Con (some («namespace».Short (implode (lit "Looped")))) [])])],
              Con (some («namespace».Short (implode (lit "Ev"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pnt"))),
                      Con (some («namespace».Short (implode (lit "Ntopleveldecs")))) []],
                  Ident («namespace».Short (implode (lit "v113"))),
                  Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Done")))) [],
                  Con (some («namespace».Short (implode (lit "Failed")))) []]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "Looped")))) []),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v112"))],
              Ident («namespace».Short (implode (lit "v112"))))]])

/- HOL4: parserProg_env_127 = write «cml_parse_ntopleveldecs» cml_parse_ntopleveldecs_v parserProg_env_126 -/
def parserProg_env_127 : sem_env v :=
  write (implode (lit "cml_parse_ntopleveldecs")) cml_parse_ntopleveldecs_v parserProg_env_126

/- HOL4: pegresult_bind_v =
  Closure (merge_env parserProg_env_127 (merge_env lexerProg_env_24 init_env)) «v7»
    (Fun «v8»
       (Fun «v6»
          (Mat (App Opapp [Var (Short «v7»); Var (Short «v6»)])
             [(Pcon (SOME (Short «Success»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
               App Opapp [App Opapp [Var (Short «v8»); Var (Short «v2»)]; Var (Short «v3»)]);
              (Pcon (SOME (Short «Failure_1»)) [Pvar «v5»; Pvar «v4»],
               Con (SOME (Short «Failure_1»)) [Var (Short «v5»); Var (Short «v4»)])]))) -/
def pegresult_bind_v : v :=
  Closure (merge_env parserProg_env_127 (merge_env lexerProg_env_24 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v6"))
        (Mat
          (App Opapp [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))])
          [(Pcon (some («namespace».Short (implode (lit "Success"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Failure_1"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Con (some («namespace».Short (implode (lit "Failure_1"))))
                [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))])])))

/- HOL4: parserProg_env_128 = write «pegresult_bind» pegresult_bind_v parserProg_env_127 -/
def parserProg_env_128 : sem_env v :=
  write (implode (lit "pegresult_bind")) pegresult_bind_v parserProg_env_127

/- HOL4: toks_to_loc_v =
  Closure (merge_env parserProg_env_128 (merge_env lexerProg_env_24 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],Var (Short «unknown_loc»));
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))])]) -/
def toks_to_loc_v : v :=
  Closure (merge_env parserProg_env_128 (merge_env lexerProg_env_24 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Ident («namespace».Short (implode (lit "unknown_loc")))),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v1"))))])])

/- HOL4: parserProg_env_129 = write «toks_to_loc» toks_to_loc_v parserProg_env_128 -/
def parserProg_env_129 : sem_env v := write (implode (lit "toks_to_loc")) toks_to_loc_v parserProg_env_128

/- HOL4: optlift_v =
  Closure (merge_env parserProg_env_129 (merge_env lexerProg_env_24 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «None»)) [],
         Fun «v1»
           (Con (SOME (Short «Failure_1»))
              [App Opapp [Var (Short «toks_to_loc»); Var (Short «v1»)];
               Con (SOME (Short «::»))
                 [Lit (Char #"O");
                  Con (SOME (Short «::»))
                    [Lit (Char #"p");
                     Con (SOME (Short «::»))
                       [Lit (Char #"t");
                        Con (SOME (Short «::»))
                          [Lit (Char #"i");
                           Con (SOME (Short «::»))
                             [Lit (Char #"o");
                              Con (SOME (Short «::»))
                                [Lit (Char #"n");
                                 Con (SOME (Short «::»))
                                   [Lit (Char #" ");
                                    Con (SOME (Short «::»))
                                      [Lit (Char #"=");
                                       Con (SOME (Short «::»))
                                         [Lit (Char #" ");
                                          Con (SOME (Short «::»))
                                            [Lit (Char #"N");
                                             Con (SOME (Short «::»))
                                               [Lit (Char #"O");
                                                Con (SOME (Short «::»))
                                                  [Lit (Char #"N");
                                                   Con (SOME (Short «::»)) [Lit (Char #"E"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]));
        (Pcon (SOME (Short «Some»)) [Pvar «v3»],
         Fun «v2» (Con (SOME (Short «Success»)) [Var (Short «v2»); Var (Short «v3»); Con (SOME (Short «None»)) []]))]) -/
def optlift_v : v :=
  Closure (merge_env parserProg_env_129 (merge_env lexerProg_env_24 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Fun (implode (lit "v1"))
            (Con (some («namespace».Short (implode (lit "Failure_1"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "toks_to_loc"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 79)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 112)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 116)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 105)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 111)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 110)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 32)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 61)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 32)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 78)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 79)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 78)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 69)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]]]]]]]]])),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
          Fun (implode (lit "v2"))
            (Con (some («namespace».Short (implode (lit "Success"))))
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Short (implode (lit "None")))) []]))])

/- HOL4: parserProg_env_130 = write «optlift» optlift_v parserProg_env_129 -/
def parserProg_env_130 : sem_env v := write (implode (lit "optlift")) optlift_v parserProg_env_129

/- HOL4: parse_prog_v =
  Closure (merge_env parserProg_env_130 (merge_env lexerProg_env_24 init_env)) «v3_x_»
    (App Opapp
       [App Opapp
          [App Opapp [Var (Short «pegresult_bind»); Var (Short «cml_parse_ntopleveldecs»)];
           Fun «v2»
             (App Opapp
                [App Opapp
                   [Var (Short «pegresult_bind»);
                    App Opapp [Var (Short «optlift»); App Opapp [Var (Short «ohd»); Var (Short «v2»)]]];
                 Fun «v1»
                   (App Opapp [Var (Short «optlift»); App Opapp [Var (Short «ptree_topleveldecs»); Var (Short «v1»)]])])];
        Var (Short «v3_x_»)]) -/
def parse_prog_v : v :=
  Closure (merge_env parserProg_env_130 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pegresult_bind"))),
                Ident («namespace».Short (implode (lit "cml_parse_ntopleveldecs")))],
            Fun (implode (lit "v2"))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pegresult_bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "optlift"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "ohd"))),
                              Ident («namespace».Short (implode (lit "v2")))]]],
                  Fun (implode (lit "v1"))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "optlift"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "ptree_topleveldecs"))),
                            Ident («namespace».Short (implode (lit "v1")))]])])],
        Ident («namespace».Short (implode (lit "v3_x_")))])

/- HOL4: parserProg_env_131 = write «parse_prog» parse_prog_v parserProg_env_130 -/
def parserProg_env_131 : sem_env v := write (implode (lit "parse_prog")) parse_prog_v parserProg_env_130

/- HOL4: (∀atok bnt cvalue err x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (ksym x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v13_1 v13_2 v13_3.
       v = Conv (SOME (TypeStamp «Ksym» 174 0)) [v13_1; v13_2; v13_3] ∧
       PEG_PEGSYM_TYPE atok bnt cvalue err x_3_x1_1_ v13_1 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_2_x1_2_ v13_2 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_1_x1_3_ v13_3) ∧
  (∀atok bnt cvalue err x_5_x2_1_ x_4_x2_2_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (appf1 x_5_x2_1_ x_4_x2_2_) v ⇔
     ∃v12_1 v12_2.
       v = Conv (SOME (TypeStamp «Appf1» 174 1)) [v12_1; v12_2] ∧ (cvalue --> cvalue) x_5_x2_1_ v12_1 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_4_x2_2_ v12_2) ∧
  (∀atok bnt cvalue err x_7_x3_1_ x_6_x3_2_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (appf2 x_7_x3_1_ x_6_x3_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Appf2» 174 2)) [v11_1; v11_2] ∧ (cvalue --> cvalue --> cvalue) x_7_x3_1_ v11_1 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_6_x3_2_ v11_2) ∧
  (∀atok bnt cvalue err x_8_x4_1_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (dropErr x_8_x4_1_) v ⇔
     ∃v10_1. v = Conv (SOME (TypeStamp «Droperr» 174 3)) [v10_1] ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_8_x4_1_ v10_1) ∧
  (∀atok bnt cvalue err x_11_x5_1_ x_10_x5_2_ x_9_x5_3_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (addErr x_11_x5_1_ x_10_x5_2_ x_9_x5_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Adderr» 174 4)) [v9_1; v9_2; v9_3] ∧ LOCATION_LOCS_TYPE x_11_x5_1_ v9_1 ∧
       err x_10_x5_2_ v9_2 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_9_x5_3_ v9_3) ∧
  (∀atok bnt cvalue err x_12_x6_1_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (cmpErrs x_12_x6_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Cmperrs» 174 5)) [v8_1] ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_12_x6_1_ v8_1) ∧
  (∀atok bnt cvalue err x_14_x7_1_ x_13_x7_2_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (cmpEO x_14_x7_1_ x_13_x7_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Cmpeo» 174 6)) [v7_1; v7_2] ∧
       OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_14_x7_1_ v7_1 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_13_x7_2_ v7_2) ∧
  (∀atok bnt cvalue err x_17_x8_1_ x_16_x8_2_ x_15_x8_3_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (returnTo x_17_x8_1_ x_16_x8_2_ x_15_x8_3_) v ⇔
     ∃v6_1 v6_2 v6_3.
       v = Conv (SOME (TypeStamp «Returnto» 174 7)) [v6_1; v6_2; v6_3] ∧
       LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_17_x8_1_ v6_1 ∧ LIST_TYPE (OPTION_TYPE cvalue) x_16_x8_2_ v6_2 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_15_x8_3_ v6_3) ∧
  (∀atok bnt cvalue err x_19_x9_1_ x_18_x9_2_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (restoreEO x_19_x9_1_ x_18_x9_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Restoreeo» 174 8)) [v5_1; v5_2] ∧
       OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_19_x9_1_ v5_1 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_18_x9_2_ v5_2) ∧
  (∀atok bnt cvalue err x_21_x10_1_ x_20_x10_2_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (poplist x_21_x10_1_ x_20_x10_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Poplist» 174 9)) [v4_1; v4_2] ∧ (LIST_TYPE cvalue --> cvalue) x_21_x10_1_ v4_1 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_20_x10_2_ v4_2) ∧
  (∀atok bnt cvalue err x_24_x11_1_ x_23_x11_2_ x_22_x11_3_ v.
     PEGEXEC_KONT_TYPE atok bnt cvalue err (listsym x_24_x11_1_ x_23_x11_2_ x_22_x11_3_) v ⇔
     ∃v3_1 v3_2 v3_3.
       v = Conv (SOME (TypeStamp «Listsym» 174 10)) [v3_1; v3_2; v3_3] ∧
       PEG_PEGSYM_TYPE atok bnt cvalue err x_24_x11_1_ v3_1 ∧ (LIST_TYPE cvalue --> cvalue) x_23_x11_2_ v3_2 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_22_x11_3_ v3_3) ∧
  (∀atok bnt cvalue err v. PEGEXEC_KONT_TYPE atok bnt cvalue err done v ⇔ v = Conv (SOME (TypeStamp «Done» 174 11)) []) ∧
  ∀atok bnt cvalue err v.
    PEGEXEC_KONT_TYPE atok bnt cvalue err failed v ⇔ v = Conv (SOME (TypeStamp «Failed» 174 12)) [] -/
def PEGEXEC_KONT_TYPE {atokT bntT cvalueT errT : Type} : (atokT → semanticPrimitives.v → Prop) → (bntT → semanticPrimitives.v → Prop) → (cvalueT → semanticPrimitives.v → Prop) → (errT → semanticPrimitives.v → Prop) → kont atokT bntT cvalueT errT → semanticPrimitives.v → Prop
  | atok, bnt, cvalue, err, ksym x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v13_1 v13_2 v13_3,
      v = Conv (some (TypeStamp (implode (lit "Ksym")) 174 0)) [v13_1, v13_2, v13_3] ∧
        PEG_PEGSYM_TYPE atok bnt cvalue err x_3_x1_1_ v13_1 ∧
          PEGEXEC_KONT_TYPE atok bnt cvalue err x_2_x1_2_ v13_2 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_1_x1_3_ v13_3
  | atok, bnt, cvalue, err, appf1 x_5_x2_1_ x_4_x2_2_, v =>
    ∃ v12_1 v12_2,
      v = Conv (some (TypeStamp (implode (lit "Appf1")) 174 1)) [v12_1, v12_2] ∧
        Arrow cvalue cvalue x_5_x2_1_ v12_1 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_4_x2_2_ v12_2
  | atok, bnt, cvalue, err, appf2 x_7_x3_1_ x_6_x3_2_, v =>
    ∃ v11_1 v11_2,
      v = Conv (some (TypeStamp (implode (lit "Appf2")) 174 2)) [v11_1, v11_2] ∧
        Arrow cvalue (Arrow cvalue cvalue) x_7_x3_1_ v11_1 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_6_x3_2_ v11_2
  | atok, bnt, cvalue, err, dropErr x_8_x4_1_, v =>
    ∃ v10_1,
      v = Conv (some (TypeStamp (implode (lit "Droperr")) 174 3)) [v10_1] ∧
        PEGEXEC_KONT_TYPE atok bnt cvalue err x_8_x4_1_ v10_1
  | atok, bnt, cvalue, err, addErr x_11_x5_1_ x_10_x5_2_ x_9_x5_3_, v =>
    ∃ v9_1 v9_2 v9_3,
      v = Conv (some (TypeStamp (implode (lit "Adderr")) 174 4)) [v9_1, v9_2, v9_3] ∧
        LOCATION_LOCS_TYPE x_11_x5_1_ v9_1 ∧ err x_10_x5_2_ v9_2 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_9_x5_3_ v9_3
  | atok, bnt, cvalue, err, cmpErrs x_12_x6_1_, v =>
    ∃ v8_1,
      v = Conv (some (TypeStamp (implode (lit "Cmperrs")) 174 5)) [v8_1] ∧
        PEGEXEC_KONT_TYPE atok bnt cvalue err x_12_x6_1_ v8_1
  | atok, bnt, cvalue, err, cmpEO x_14_x7_1_ x_13_x7_2_, v =>
    ∃ v7_1 v7_2,
      v = Conv (some (TypeStamp (implode (lit "Cmpeo")) 174 6)) [v7_1, v7_2] ∧
        OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_14_x7_1_ v7_1 ∧
          PEGEXEC_KONT_TYPE atok bnt cvalue err x_13_x7_2_ v7_2
  | atok, bnt, cvalue, err, returnTo x_17_x8_1_ x_16_x8_2_ x_15_x8_3_, v =>
    ∃ v6_1 v6_2 v6_3,
      v = Conv (some (TypeStamp (implode (lit "Returnto")) 174 7)) [v6_1, v6_2, v6_3] ∧
        LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_17_x8_1_ v6_1 ∧
          LIST_TYPE (OPTION_TYPE cvalue) x_16_x8_2_ v6_2 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_15_x8_3_ v6_3
  | atok, bnt, cvalue, err, restoreEO x_19_x9_1_ x_18_x9_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Restoreeo")) 174 8)) [v5_1, v5_2] ∧
        OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_19_x9_1_ v5_1 ∧
          PEGEXEC_KONT_TYPE atok bnt cvalue err x_18_x9_2_ v5_2
  | atok, bnt, cvalue, err, poplist x_21_x10_1_ x_20_x10_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Poplist")) 174 9)) [v4_1, v4_2] ∧
        Arrow (LIST_TYPE cvalue) cvalue x_21_x10_1_ v4_1 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_20_x10_2_ v4_2
  | atok, bnt, cvalue, err, listsym x_24_x11_1_ x_23_x11_2_ x_22_x11_3_, v =>
    ∃ v3_1 v3_2 v3_3,
      v = Conv (some (TypeStamp (implode (lit "Listsym")) 174 10)) [v3_1, v3_2, v3_3] ∧
        PEG_PEGSYM_TYPE atok bnt cvalue err x_24_x11_1_ v3_1 ∧
          Arrow (LIST_TYPE cvalue) cvalue x_23_x11_2_ v3_2 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_22_x11_3_ v3_3
  | atok, bnt, cvalue, err, done, v => v = Conv (some (TypeStamp (implode (lit "Done")) 174 11)) []
  | atok, bnt, cvalue, err, failed, v => v = Conv (some (TypeStamp (implode (lit "Failed")) 174 12)) []

/- HOL4: (∀a c e x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     PEG_PEGRESULT_TYPE a c e (Success x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Success» 175 0)) [v2_1; v2_2; v2_3] ∧ a x_3_x1_1_ v2_1 ∧ c x_2_x1_2_ v2_2 ∧
       OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE e) x_1_x1_3_ v2_3) ∧
  ∀a c e x_5_x2_1_ x_4_x2_2_ v.
    PEG_PEGRESULT_TYPE a c e (Failure x_5_x2_1_ x_4_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Failure_1» 175 1)) [v1_1; v1_2] ∧ LOCATION_LOCS_TYPE x_5_x2_1_ v1_1 ∧ e x_4_x2_2_ v1_2 -/
def PEG_PEGRESULT_TYPE {α γ ε : Type} : (α → semanticPrimitives.v → Prop) → (γ → semanticPrimitives.v → Prop) → (ε → semanticPrimitives.v → Prop) → pegresult α γ ε → semanticPrimitives.v → Prop
  | a, c, e, Success x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Success")) 175 0)) [v2_1, v2_2, v2_3] ∧
        a x_3_x1_1_ v2_1 ∧ c x_2_x1_2_ v2_2 ∧ OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE e) x_1_x1_3_ v2_3
  | a, c, e, Failure x_5_x2_1_ x_4_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Failure_1")) 175 1)) [v1_1, v1_2] ∧
        LOCATION_LOCS_TYPE x_5_x2_1_ v1_1 ∧ e x_4_x2_2_ v1_2

/- HOL4: (∀atok bnt cvalue err x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_ v.
     PEGEXEC_EVALCASE_TYPE atok bnt cvalue err
       (pegexec$EV x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7.
       v = Conv (SOME (TypeStamp «Ev» 176 0)) [v4_1; v4_2; v4_3; v4_4; v4_5; v4_6; v4_7] ∧
       PEG_PEGSYM_TYPE atok bnt cvalue err x_7_x1_1_ v4_1 ∧
       LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_6_x1_2_ v4_2 ∧ LIST_TYPE (OPTION_TYPE cvalue) x_5_x1_3_ v4_3 ∧
       OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_4_x1_4_ v4_4 ∧
       LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_3_x1_5_ v4_5 ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_2_x1_6_ v4_6 ∧ PEGEXEC_KONT_TYPE atok bnt cvalue err x_1_x1_7_ v4_7) ∧
  (∀atok bnt cvalue err x_12_x2_1_ x_11_x2_2_ x_10_x2_3_ x_9_x2_4_ x_8_x2_5_ v.
     PEGEXEC_EVALCASE_TYPE atok bnt cvalue err (pegexec$AP x_12_x2_1_ x_11_x2_2_ x_10_x2_3_ x_9_x2_4_ x_8_x2_5_) v ⇔
     ∃v3_1 v3_2 v3_3 v3_4 v3_5.
       v = Conv (SOME (TypeStamp «Ap» 176 1)) [v3_1; v3_2; v3_3; v3_4; v3_5] ∧
       PEGEXEC_KONT_TYPE atok bnt cvalue err x_12_x2_1_ v3_1 ∧
       LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_11_x2_2_ v3_2 ∧ LIST_TYPE (OPTION_TYPE cvalue) x_10_x2_3_ v3_3 ∧
       OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_9_x2_4_ v3_4 ∧
       LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_8_x2_5_ v3_5) ∧
  (∀atok bnt cvalue err x_13_x3_1_ v.
     PEGEXEC_EVALCASE_TYPE atok bnt cvalue err (Result x_13_x3_1_) v ⇔
     ∃v2_1.
       v = Conv (SOME (TypeStamp «Result» 176 2)) [v2_1] ∧
       PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE)) cvalue err x_13_x3_1_ v2_1) ∧
  ∀atok bnt cvalue err v.
    PEGEXEC_EVALCASE_TYPE atok bnt cvalue err Looped v ⇔ v = Conv (SOME (TypeStamp «Looped» 176 3)) [] -/
def PEGEXEC_EVALCASE_TYPE {atokT bntT cvalueT errT : Type} : (atokT → semanticPrimitives.v → Prop) → (bntT → semanticPrimitives.v → Prop) → (cvalueT → semanticPrimitives.v → Prop) → (errT → semanticPrimitives.v → Prop) → evalcase atokT bntT cvalueT errT → semanticPrimitives.v → Prop
  | atok, bnt, cvalue, err, EV x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7,
      v = Conv (some (TypeStamp (implode (lit "Ev")) 176 0)) [v4_1, v4_2, v4_3, v4_4, v4_5, v4_6, v4_7] ∧
        PEG_PEGSYM_TYPE atok bnt cvalue err x_7_x1_1_ v4_1 ∧
          LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_6_x1_2_ v4_2 ∧
            LIST_TYPE (OPTION_TYPE cvalue) x_5_x1_3_ v4_3 ∧
              OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_4_x1_4_ v4_4 ∧
                LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_3_x1_5_ v4_5 ∧
                  PEGEXEC_KONT_TYPE atok bnt cvalue err x_2_x1_6_ v4_6 ∧
                    PEGEXEC_KONT_TYPE atok bnt cvalue err x_1_x1_7_ v4_7
  | atok, bnt, cvalue, err, AP x_12_x2_1_ x_11_x2_2_ x_10_x2_3_ x_9_x2_4_ x_8_x2_5_, v =>
    ∃ v3_1 v3_2 v3_3 v3_4 v3_5,
      v = Conv (some (TypeStamp (implode (lit "Ap")) 176 1)) [v3_1, v3_2, v3_3, v3_4, v3_5] ∧
        PEGEXEC_KONT_TYPE atok bnt cvalue err x_12_x2_1_ v3_1 ∧
          LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE) x_11_x2_2_ v3_2 ∧
            LIST_TYPE (OPTION_TYPE cvalue) x_10_x2_3_ v3_3 ∧
              OPTION_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_9_x2_4_ v3_4 ∧
                LIST_TYPE (PAIR_TYPE LOCATION_LOCS_TYPE err) x_8_x2_5_ v3_5
  | atok, bnt, cvalue, err, Result x_13_x3_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Result")) 176 2)) [v2_1] ∧
        PEG_PEGRESULT_TYPE (LIST_TYPE (PAIR_TYPE atok LOCATION_LOCS_TYPE)) cvalue err x_13_x3_1_ v2_1
  | atok, bnt, cvalue, err, Looped, v => v = Conv (some (TypeStamp (implode (lit "Looped")) 176 3)) []

/- HOL4: parserProg_env_132 = write_mod «parserProg» parserProg_env_131 lexerProg_env_24 -/
def parserProg_env_132 : sem_env v :=
  write_mod (implode (lit "parserProg")) parserProg_env_131 lexerProg_env_24

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CMLPTREECONVERSION_LET_DEC_TYPE (LetVal x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Letval» 172 0)) [v3_1; v3_2] ∧ PAT_TYPE x_2_x1_1_ v3_1 ∧ EXP_TYPE x_1_x1_2_ v3_2) ∧
  (∀x_3_x2_1_ v.
     CMLPTREECONVERSION_LET_DEC_TYPE (LetFun x_3_x2_1_) v ⇔
     ∃v2_1.
       v = Conv (SOME (TypeStamp «Letfun» 172 1)) [v2_1] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x_3_x2_1_ v2_1) ∧
  ∀x_5_x3_1_ x_4_x3_2_ v.
    CMLPTREECONVERSION_LET_DEC_TYPE (LetOpen x_5_x3_1_ x_4_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Letopen» 172 2)) [v1_1; v1_2] ∧ LOCS_TYPE x_5_x3_1_ v1_1 ∧
      LIST_TYPE STRING_TYPE x_4_x3_2_ v1_2 -/
def CMLPTREECONVERSION_LET_DEC_TYPE : let_dec → semanticPrimitives.v → Prop
  | LetVal x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Letval")) 172 0)) [v3_1, v3_2] ∧
        PAT_TYPE x_2_x1_1_ v3_1 ∧ EXP_TYPE x_1_x1_2_ v3_2
  | LetFun x_3_x2_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Letfun")) 172 1)) [v2_1] ∧
        LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x_3_x2_1_ v2_1
  | LetOpen x_5_x3_1_ x_4_x3_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Letopen")) 172 2)) [v1_1, v1_2] ∧
        LOCS_TYPE x_5_x3_1_ v1_1 ∧ LIST_TYPE STRING_TYPE x_4_x3_2_ v1_2

end parserProg
