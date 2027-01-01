import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg17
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

/- HOL4: ischart_v =
  Closure (merge_env parserProg_env_111 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def ischart_v : v :=
  Closure (merge_env parserProg_env_111 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: parserProg_env_112 = write «ischart» ischart_v parserProg_env_111 -/
def parserProg_env_112 : sem_env v := write (implode (lit "ischart")) ischart_v parserProg_env_111

/- HOL4: peg_linfix_v =
  Closure (merge_env parserProg_env_112 (merge_env lexerProg_env_24 init_env)) «v7»
    (Fun «v6»
       (Fun «v5»
          (Con (SOME (Short «Seq_2»))
             [Var (Short «v6»);
              Con (SOME (Short «Rpt»))
                [Con (SOME (Short «Seq_2»)) [Var (Short «v5»); Var (Short «v6»); Var (Short «list_append»)];
                 Var (Long «List» (Short «concat»))];
              Fun «v4»
                (Fun «v3»
                   (Mat (Var (Short «v4»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «::»))
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «mk_linfix»); Var (Short «v7»)];
                                 App Opapp
                                   [App Opapp [Var (Short «mknd»); Var (Short «v7»)];
                                    Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]];
                              Var (Short «v3»)]; Con (SOME (Short «[]»)) []])]))]))) -/
def peg_linfix_v : v :=
  Closure (merge_env parserProg_env_112 (merge_env lexerProg_env_24 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Con (some («namespace».Short (implode (lit "Seq_2"))))
          [Ident («namespace».Short (implode (lit "v6"))),
            Con (some («namespace».Short (implode (lit "Rpt"))))
              [Con (some («namespace».Short (implode (lit "Seq_2"))))
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v6"))),
                    Ident («namespace».Short (implode (lit "list_append")))],
                Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat"))))],
            Fun (implode (lit "v4"))
              (Fun (implode (lit "v3"))
                (Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "mk_linfix"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "mknd"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []])]))])))

/- HOL4: parserProg_env_113 = write «peg_linfix» peg_linfix_v parserProg_env_112 -/
def parserProg_env_113 : sem_env v := write (implode (lit "peg_linfix")) peg_linfix_v parserProg_env_112

/- HOL4: istyvart_v =
  Closure (merge_env parserProg_env_113 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def istyvart_v : v :=
  Closure (merge_env parserProg_env_113 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: parserProg_env_114 = write «istyvart» istyvart_v parserProg_env_113 -/
def parserProg_env_114 : sem_env v := write (implode (lit "istyvart")) istyvart_v parserProg_env_113

/- HOL4: isalphasym_v =
  Closure (merge_env parserProg_env_114 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def isalphasym_v : v :=
  Closure (merge_env parserProg_env_114 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: parserProg_env_115 = write «isalphasym» isalphasym_v parserProg_env_114 -/
def parserProg_env_115 : sem_env v := write (implode (lit "isalphasym")) isalphasym_v parserProg_env_114

/- HOL4: islongidt_v =
  Closure (merge_env parserProg_env_115 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def islongidt_v : v :=
  Closure (merge_env parserProg_env_115 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: parserProg_env_116 = write «islongidt» islongidt_v parserProg_env_115 -/
def parserProg_env_116 : sem_env v := write (implode (lit "islongidt")) islongidt_v parserProg_env_115

/- HOL4: iswordt_v =
  Closure (merge_env parserProg_env_116 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Long «lexerProg» (Short «Whitespacet»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Newlinet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lexerrort»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hasht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rpart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Start»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Commat»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Arrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Dotst»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Colont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sealt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Semicolont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Equalst»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Darrowt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbrackt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Underbart»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Bart»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rbracet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Andalsot»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ast»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Caset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Datatypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Elset»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Endt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Eqtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Exceptiont»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Fnt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Funt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Handlet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ift»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Int»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Includet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Lett»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Localt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Oft»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Opent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Orelset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Raiset»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Rect»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sharingt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Sigt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Signaturet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structt»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Structuret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Thent»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Typet»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Valt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wheret»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Whilet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Witht»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Withtypet»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def iswordt_v : v :=
  Closure (merge_env parserProg_env_116 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: parserProg_env_117 = write «iswordt» iswordt_v parserProg_env_116 -/
def parserProg_env_117 : sem_env v := write (implode (lit "iswordt")) iswordt_v parserProg_env_116

/- HOL4: toksymp_v =
  Closure (merge_env parserProg_env_117 (merge_env lexerProg_env_24 init_env)) «v3»
    (Con (SOME (Short «Tok_1»))
       [Fun «v2»
          (App Equality
             [Mat (App Opapp [Var (Short «destsymbolt»); Var (Short «v2»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  App Opapp [Var (Short «option_guard»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])];
              Con (SOME (Short «Some»)) [Con NONE []]]); Var (Short «mktoklf»)]) -/
def toksymp_v : v :=
  Closure (merge_env parserProg_env_117 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Con (some («namespace».Short (implode (lit "Tok_1"))))
      [Fun (implode (lit "v2"))
          (App Equality
            [Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "destsymbolt"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "option_guard"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v1")))]])],
              Con (some («namespace».Short (implode (lit "Some")))) [Con none []]]),
        Ident («namespace».Short (implode (lit "mktoklf")))])

/- HOL4: parserProg_env_118 = write «toksymp» toksymp_v parserProg_env_117 -/
def parserProg_env_118 : sem_env v := write (implode (lit "toksymp")) toksymp_v parserProg_env_117

end parserProg
