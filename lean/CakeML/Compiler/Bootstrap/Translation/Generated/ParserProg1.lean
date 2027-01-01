import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.FromWordProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.LexerProg
import CakeML.Compiler.Bootstrap.Translation.ParserProg
import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Compiler.Parsing.CmlPEGSaved
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Grammar
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.Location
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.ParserSizes
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.Peg
import CakeML.Prelude.PegExec
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Semantics.Gram
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Tokens
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Compiler.Bootstrap.Translation.Generated.LexerProg
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: parserProg_env =
  write_cons «Naddops» (0,TypeStamp «Naddops» 171 74)
    (write_cons «Nandfdecls» (0,TypeStamp «Nandfdecls» 171 73)
       (write_cons «Ncompops» (0,TypeStamp «Ncompops» 171 72)
          (write_cons «Nconstructorname» (0,TypeStamp «Nconstructorname» 171 71)
             (write_cons «Ndtype» (0,TypeStamp «Ndtype» 171 70)
                (write_cons «Ndconstructor» (0,TypeStamp «Ndconstructor» 171 69)
                   (write_cons «Ndecl» (0,TypeStamp «Ndecl» 171 68)
                      (write_cons «Ndecls» (0,TypeStamp «Ndecls» 171 67)
                         (write_cons «Ndtypecons» (0,TypeStamp «Ndtypecons» 171 66)
                            (write_cons «Ndtypedecl» (0,TypeStamp «Ndtypedecl» 171 65)
                               (write_cons «Ndtypedecls» (0,TypeStamp «Ndtypedecls» 171 64)
                                  (write_cons «Ne» (0,TypeStamp «Ne» 171 63)
                                     (write_cons «Neadd» (0,TypeStamp «Neadd» 171 62)
                                        (write_cons «Neapp» (0,TypeStamp «Neapp» 171 61)
                                           (write_cons «Nebase» (0,TypeStamp «Nebase» 171 60)
                                              (write_cons «Nebefore» (0,TypeStamp «Nebefore» 171 59)
                                                 (write_cons «Necomp» (0,TypeStamp «Necomp» 171 58)
                                                    (write_cons «Nehandle» (0,TypeStamp «Nehandle» 171 57)
                                                       (write_cons «Nelist1» (0,TypeStamp «Nelist1» 171 56)
                                                          (write_cons «Nelist2» (0,TypeStamp «Nelist2» 171 55)
                                                             (write_cons «Nelistop» (0,TypeStamp «Nelistop» 171 54)
                                                                (write_cons «Neliteral» (0,TypeStamp «Neliteral» 171 53)
                                                                   (write_cons «Nelogicand»
                                                                      (0,TypeStamp «Nelogicand» 171 52)
                                                                      (write_cons «Nelogicor»
                                                                         (0,TypeStamp «Nelogicor» 171 51)
                                                                         (write_cons «Nemult»
                                                                            (0,TypeStamp «Nemult» 171 50)
                                                                            (write_cons «Nerel»
                                                                               (0,TypeStamp «Nerel» 171 49)
                                                                               (write_cons «Neseq»
                                                                                  (0,TypeStamp «Neseq» 171 48)
                                                                                  (write_cons «Netuple»
                                                                                     (0,TypeStamp «Netuple» 171 47)
                                                                                     (write_cons «Netyped»
                                                                                        (0,TypeStamp «Netyped» 171 46)
                                                                                        (write_cons «Nfdecl»
                                                                                           (0,TypeStamp «Nfdecl» 171 45)
                                                                                           (write_cons «Nfqv»
                                                                                              (0,TypeStamp «Nfqv» 171 44)
                                                                                              (write_cons «Nletdec»
                                                                                                 (0,
                                                                                                  TypeStamp «Nletdec»
                                                                                                    171 43)
                                                                                                 (write_cons «Nletdecs»
                                                                                                    (0,
                                                                                                     TypeStamp
                                                                                                       «Nletdecs» 171 42)
                                                                                                    (write_cons
                                                                                                       «Nlistops»
                                                                                                       (0,
                                                                                                        TypeStamp
                                                                                                          «Nlistops» 171
                                                                                                          41)
                                                                                                       (write_cons
                                                                                                          «Nmodpath»
                                                                                                          (0,
                                                                                                           TypeStamp
                                                                                                             «Nmodpath»
                                                                                                             171 40)
                                                                                                          (write_cons
                                                                                                             «Nmultops»
                                                                                                             (0,
                                                                                                              TypeStamp
                                                                                                                «Nmultops»
                                                                                                                171 39)
                                                                                                             (write_cons
                                                                                                                «Nnonetopleveldecs»
                                                                                                                (0,
                                                                                                                 TypeStamp
                                                                                                                   «Nnonetopleveldecs»
                                                                                                                   171
                                                                                                                   38)
                                                                                                                (write_cons
                                                                                                                   «Nopid»
                                                                                                                   (0,
                                                                                                                    TypeStamp
                                                                                                                      «Nopid»
                                                                                                                      171
                                                                                                                      37)
                                                                                                                   (write_cons
                                                                                                                      «Nopttypeqn»
                                                                                                                      (0,
                                                                                                                       TypeStamp
                                                                                                                         «Nopttypeqn»
                                                                                                                         171
                                                                                                                         36)
                                                                                                                      (write_cons
                                                                                                                         «Noptionalsignatureascription»
                                                                                                                         (0,
                                                                                                                          TypeStamp
                                                                                                                            «Noptionalsignatureascription»
                                                                                                                            171
                                                                                                                            35)
                                                                                                                         (write_cons
                                                                                                                            «Npconapp»
                                                                                                                            (0,
                                                                                                                             TypeStamp
                                                                                                                               «Npconapp»
                                                                                                                               171
                                                                                                                               34)
                                                                                                                            (write_cons
                                                                                                                               «Npe»
                                                                                                                               (0,
                                                                                                                                TypeStamp
                                                                                                                                  «Npe»
                                                                                                                                  171
                                                                                                                                  33)
                                                                                                                               (write_cons
                                                                                                                                  «Npes»
                                                                                                                                  (0,
                                                                                                                                   TypeStamp
                                                                                                                                     «Npes»
                                                                                                                                     171
                                                                                                                                     32)
                                                                                                                                  (write_cons
                                                                                                                                     «Npesfx»
                                                                                                                                     (0,
                                                                                                                                      TypeStamp
                                                                                                                                        «Npesfx»
                                                                                                                                        171
                                                                                                                                        31)
                                                                                                                                     (write_cons
                                                                                                                                        «Nptbase»
                                                                                                                                        (0,
                                                                                                                                         TypeStamp
                                                                                                                                           «Nptbase»
                                                                                                                                           171
                                                                                                                                           30)
                                                                                                                                        (write_cons
                                                                                                                                           «Nptype»
                                                                                                                                           (0,
                                                                                                                                            TypeStamp
                                                                                                                                              «Nptype»
                                                                                                                                              171
                                                                                                                                              29)
                                                                                                                                           (write_cons
                                                                                                                                              «Npapp»
                                                                                                                                              (0,
                                                                                                                                               TypeStamp
                                                                                                                                                 «Npapp»
                                                                                                                                                 171
                                                                                                                                                 28)
                                                                                                                                              (write_cons
                                                                                                                                                 «Npas»
                                                                                                                                                 (0,
                                                                                                                                                  TypeStamp
                                                                                                                                                    «Npas»
                                                                                                                                                    171
                                                                                                                                                    27)
                                                                                                                                                 (write_cons
                                                                                                                                                    «Npattern»
                                                                                                                                                    (0,
                                                                                                                                                     TypeStamp
                                                                                                                                                       «Npattern»
                                                                                                                                                       171
                                                                                                                                                       26)
                                                                                                                                                    (write_cons
                                                                                                                                                       «Npatternlist»
                                                                                                                                                       (0,
                                                                                                                                                        TypeStamp
                                                                                                                                                          «Npatternlist»
                                                                                                                                                          171
                                                                                                                                                          25)
                                                                                                                                                       (write_cons
                                                                                                                                                          «Npbase»
                                                                                                                                                          (0,
                                                                                                                                                           TypeStamp
                                                                                                                                                             «Npbase»
                                                                                                                                                             171
                                                                                                                                                             24)
                                                                                                                                                          (write_cons
                                                                                                                                                             «Npbaselist1»
                                                                                                                                                             (0,
                                                                                                                                                              TypeStamp
                                                                                                                                                                «Npbaselist1»
                                                                                                                                                                171
                                                                                                                                                                23)
                                                                                                                                                             (write_cons
                                                                                                                                                                «Npcons»
                                                                                                                                                                (0,
                                                                                                                                                                 TypeStamp
                                                                                                                                                                   «Npcons»
                                                                                                                                                                   171
                                                                                                                                                                   22)
                                                                                                                                                                (write_cons
                                                                                                                                                                   «Nptuple»
                                                                                                                                                                   (0,
                                                                                                                                                                    TypeStamp
                                                                                                                                                                      «Nptuple»
                                                                                                                                                                      171
                                                                                                                                                                      21)
                                                                                                                                                                   (write_cons
                                                                                                                                                                      «Nrelops»
                                                                                                                                                                      (0,
                                                                                                                                                                       TypeStamp
                                                                                                                                                                         «Nrelops»
                                                                                                                                                                         171
                                                                                                                                                                         20)
                                                                                                                                                                      (write_cons
                                                                                                                                                                         «Nsignaturevalue»
                                                                                                                                                                         (0,
                                                                                                                                                                          TypeStamp
                                                                                                                                                                            «Nsignaturevalue»
                                                                                                                                                                            171
                                                                                                                                                                            19)
                                                                                                                                                                         (write_cons
                                                                                                                                                                            «Nspecline»
                                                                                                                                                                            (0,
                                                                                                                                                                             TypeStamp
                                                                                                                                                                               «Nspecline»
                                                                                                                                                                               171
                                                                                                                                                                               18)
                                                                                                                                                                            (write_cons
                                                                                                                                                                               «Nspeclinelist»
                                                                                                                                                                               (0,
                                                                                                                                                                                TypeStamp
                                                                                                                                                                                  «Nspeclinelist»
                                                                                                                                                                                  171
                                                                                                                                                                                  17)
                                                                                                                                                                               (write_cons
                                                                                                                                                                                  «Nstructname»
                                                                                                                                                                                  (0,
                                                                                                                                                                                   TypeStamp
                                                                                                                                                                                     «Nstructname»
                                                                                                                                                                                     171
                                                                                                                                                                                     16)
                                                                                                                                                                                  (write_cons
                                                                                                                                                                                     «Nstructure»
                                                                                                                                                                                     (0,
                                                                                                                                                                                      TypeStamp
                                                                                                                                                                                        «Nstructure»
                                                                                                                                                                                        171
                                                                                                                                                                                        15)
                                                                                                                                                                                     (write_cons
                                                                                                                                                                                        «Ntbase»
                                                                                                                                                                                        (0,
                                                                                                                                                                                         TypeStamp
                                                                                                                                                                                           «Ntbase»
                                                                                                                                                                                           171
                                                                                                                                                                                           14)
                                                                                                                                                                                        (write_cons
                                                                                                                                                                                           «Ntbaselist»
                                                                                                                                                                                           (0,
                                                                                                                                                                                            TypeStamp
                                                                                                                                                                                              «Ntbaselist»
                                                                                                                                                                                              171
                                                                                                                                                                                              13)
                                                                                                                                                                                           (write_cons
                                                                                                                                                                                              «Ntopleveldecs»
                                                                                                                                                                                              (0,
                                                                                                                                                                                               TypeStamp
                                                                                                                                                                                                 «Ntopleveldecs»
                                                                                                                                                                                                 171
                                                                                                                                                                                                 12)
                                                                                                                                                                                              (write_cons
                                                                                                                                                                                                 «Ntyop»
                                                                                                                                                                                                 (0,
                                                                                                                                                                                                  TypeStamp
                                                                                                                                                                                                    «Ntyop»
                                                                                                                                                                                                    171
                                                                                                                                                                                                    11)
                                                                                                                                                                                                 (write_cons
                                                                                                                                                                                                    «Ntyvarlist»
                                                                                                                                                                                                    (0,
                                                                                                                                                                                                     TypeStamp
                                                                                                                                                                                                       «Ntyvarlist»
                                                                                                                                                                                                       171
                                                                                                                                                                                                       10)
                                                                                                                                                                                                    (write_cons
                                                                                                                                                                                                       «Ntype»
                                                                                                                                                                                                       (0,
                                                                                                                                                                                                        TypeStamp
                                                                                                                                                                                                          «Ntype»
                                                                                                                                                                                                          171
                                                                                                                                                                                                          9)
                                                                                                                                                                                                       (write_cons
                                                                                                                                                                                                          «Ntypeabbrevdec»
                                                                                                                                                                                                          (0,
                                                                                                                                                                                                           TypeStamp
                                                                                                                                                                                                             «Ntypeabbrevdec»
                                                                                                                                                                                                             171
                                                                                                                                                                                                             8)
                                                                                                                                                                                                          (write_cons
                                                                                                                                                                                                             «Ntypedec»
                                                                                                                                                                                                             (0,
                                                                                                                                                                                                              TypeStamp
                                                                                                                                                                                                                «Ntypedec»
                                                                                                                                                                                                                171
                                                                                                                                                                                                                7)
                                                                                                                                                                                                             (write_cons
                                                                                                                                                                                                                «Ntypelist1»
                                                                                                                                                                                                                (0,
                                                                                                                                                                                                                 TypeStamp
                                                                                                                                                                                                                   «Ntypelist1»
                                                                                                                                                                                                                   171
                                                                                                                                                                                                                   6)
                                                                                                                                                                                                                (write_cons
                                                                                                                                                                                                                   «Ntypelist2»
                                                                                                                                                                                                                   (0,
                                                                                                                                                                                                                    TypeStamp
                                                                                                                                                                                                                      «Ntypelist2»
                                                                                                                                                                                                                      171
                                                                                                                                                                                                                      5)
                                                                                                                                                                                                                   (write_cons
                                                                                                                                                                                                                      «Ntypename»
                                                                                                                                                                                                                      (0,
                                                                                                                                                                                                                       TypeStamp
                                                                                                                                                                                                                         «Ntypename»
                                                                                                                                                                                                                         171
                                                                                                                                                                                                                         4)
                                                                                                                                                                                                                      (write_cons
                                                                                                                                                                                                                         «Ntyvarn»
                                                                                                                                                                                                                         (0,
                                                                                                                                                                                                                          TypeStamp
                                                                                                                                                                                                                            «Ntyvarn»
                                                                                                                                                                                                                            171
                                                                                                                                                                                                                            3)
                                                                                                                                                                                                                         (write_cons
                                                                                                                                                                                                                            «Nuqconstructorname»
                                                                                                                                                                                                                            (0,
                                                                                                                                                                                                                             TypeStamp
                                                                                                                                                                                                                               «Nuqconstructorname»
                                                                                                                                                                                                                               171
                                                                                                                                                                                                                               2)
                                                                                                                                                                                                                            (write_cons
                                                                                                                                                                                                                               «Nuqtyop»
                                                                                                                                                                                                                               (0,
                                                                                                                                                                                                                                TypeStamp
                                                                                                                                                                                                                                  «Nuqtyop»
                                                                                                                                                                                                                                  171
                                                                                                                                                                                                                                  1)
                                                                                                                                                                                                                               (write_cons
                                                                                                                                                                                                                                  «Nv»
                                                                                                                                                                                                                                  (0,
                                                                                                                                                                                                                                   TypeStamp
                                                                                                                                                                                                                                     «Nv»
                                                                                                                                                                                                                                     171
                                                                                                                                                                                                                                     0)
                                                                                                                                                                                                                                  empty_env)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) -/
def parserProg_env : sem_env v :=
  write_cons (implode (lit "Naddops")) (0, TypeStamp (implode (lit "Naddops")) 171 74)
    (write_cons (implode (lit "Nandfdecls")) (0, TypeStamp (implode (lit "Nandfdecls")) 171 73)
      (write_cons (implode (lit "Ncompops")) (0, TypeStamp (implode (lit "Ncompops")) 171 72)
        (write_cons (implode (lit "Nconstructorname")) (0, TypeStamp (implode (lit "Nconstructorname")) 171 71)
          (write_cons (implode (lit "Ndtype")) (0, TypeStamp (implode (lit "Ndtype")) 171 70)
            (write_cons (implode (lit "Ndconstructor")) (0, TypeStamp (implode (lit "Ndconstructor")) 171 69)
              (write_cons (implode (lit "Ndecl")) (0, TypeStamp (implode (lit "Ndecl")) 171 68)
                (write_cons (implode (lit "Ndecls")) (0, TypeStamp (implode (lit "Ndecls")) 171 67)
                  (write_cons (implode (lit "Ndtypecons")) (0, TypeStamp (implode (lit "Ndtypecons")) 171 66)
                    (write_cons (implode (lit "Ndtypedecl")) (0, TypeStamp (implode (lit "Ndtypedecl")) 171 65)
                      (write_cons (implode (lit "Ndtypedecls")) (0, TypeStamp (implode (lit "Ndtypedecls")) 171 64)
                        (write_cons (implode (lit "Ne")) (0, TypeStamp (implode (lit "Ne")) 171 63)
                          (write_cons (implode (lit "Neadd")) (0, TypeStamp (implode (lit "Neadd")) 171 62)
                            (write_cons (implode (lit "Neapp")) (0, TypeStamp (implode (lit "Neapp")) 171 61)
                              (write_cons (implode (lit "Nebase")) (0, TypeStamp (implode (lit "Nebase")) 171 60)
                                (write_cons (implode (lit "Nebefore")) (0, TypeStamp (implode (lit "Nebefore")) 171 59)
                                  (write_cons (implode (lit "Necomp")) (0, TypeStamp (implode (lit "Necomp")) 171 58)
                                    (write_cons (implode (lit "Nehandle"))
                                      (0, TypeStamp (implode (lit "Nehandle")) 171 57)
                                      (write_cons (implode (lit "Nelist1"))
                                        (0, TypeStamp (implode (lit "Nelist1")) 171 56)
                                        (write_cons (implode (lit "Nelist2"))
                                          (0, TypeStamp (implode (lit "Nelist2")) 171 55)
                                          (write_cons (implode (lit "Nelistop"))
                                            (0, TypeStamp (implode (lit "Nelistop")) 171 54)
                                            (write_cons (implode (lit "Neliteral"))
                                              (0, TypeStamp (implode (lit "Neliteral")) 171 53)
                                              (write_cons (implode (lit "Nelogicand"))
                                                (0, TypeStamp (implode (lit "Nelogicand")) 171 52)
                                                (write_cons (implode (lit "Nelogicor"))
                                                  (0, TypeStamp (implode (lit "Nelogicor")) 171 51)
                                                  (write_cons (implode (lit "Nemult"))
                                                    (0, TypeStamp (implode (lit "Nemult")) 171 50)
                                                    (write_cons (implode (lit "Nerel"))
                                                      (0, TypeStamp (implode (lit "Nerel")) 171 49)
                                                      (write_cons (implode (lit "Neseq"))
                                                        (0, TypeStamp (implode (lit "Neseq")) 171 48)
                                                        (write_cons (implode (lit "Netuple"))
                                                          (0, TypeStamp (implode (lit "Netuple")) 171 47)
                                                          (write_cons (implode (lit "Netyped"))
                                                            (0, TypeStamp (implode (lit "Netyped")) 171 46)
                                                            (write_cons (implode (lit "Nfdecl"))
                                                              (0, TypeStamp (implode (lit "Nfdecl")) 171 45)
                                                              (write_cons (implode (lit "Nfqv"))
                                                                (0, TypeStamp (implode (lit "Nfqv")) 171 44)
                                                                (write_cons (implode (lit "Nletdec"))
                                                                  (0, TypeStamp (implode (lit "Nletdec")) 171 43)
                                                                  (write_cons (implode (lit "Nletdecs"))
                                                                    (0, TypeStamp (implode (lit "Nletdecs")) 171 42)
                                                                    (write_cons (implode (lit "Nlistops"))
                                                                      (0, TypeStamp (implode (lit "Nlistops")) 171 41)
                                                                      (write_cons (implode (lit "Nmodpath"))
                                                                        (0, TypeStamp (implode (lit "Nmodpath")) 171 40)
                                                                        (write_cons (implode (lit "Nmultops"))
                                                                          (0,
                                                                            TypeStamp (implode (lit "Nmultops")) 171 39)
                                                                          (write_cons
                                                                            (implode (lit "Nnonetopleveldecs"))
                                                                            (0,
                                                                              TypeStamp
                                                                                (implode (lit "Nnonetopleveldecs")) 171
                                                                                38)
                                                                            (write_cons (implode (lit "Nopid"))
                                                                              (0,
                                                                                TypeStamp (implode (lit "Nopid")) 171
                                                                                  37)
                                                                              (write_cons (implode (lit "Nopttypeqn"))
                                                                                (0,
                                                                                  TypeStamp (implode (lit "Nopttypeqn"))
                                                                                    171 36)
                                                                                (write_cons
                                                                                  (implode
                                                                                    (lit
                                                                                      "Noptionalsignatureascription"))
                                                                                  (0,
                                                                                    TypeStamp
                                                                                      (implode
                                                                                        (lit
                                                                                          "Noptionalsignatureascription"))
                                                                                      171 35)
                                                                                  (write_cons (implode (lit "Npconapp"))
                                                                                    (0,
                                                                                      TypeStamp
                                                                                        (implode (lit "Npconapp")) 171
                                                                                        34)
                                                                                    (write_cons (implode (lit "Npe"))
                                                                                      (0,
                                                                                        TypeStamp (implode (lit "Npe"))
                                                                                          171 33)
                                                                                      (write_cons (implode (lit "Npes"))
                                                                                        (0,
                                                                                          TypeStamp
                                                                                            (implode (lit "Npes")) 171
                                                                                            32)
                                                                                        (write_cons
                                                                                          (implode (lit "Npesfx"))
                                                                                          (0,
                                                                                            TypeStamp
                                                                                              (implode (lit "Npesfx"))
                                                                                              171 31)
                                                                                          (write_cons
                                                                                            (implode (lit "Nptbase"))
                                                                                            (0,
                                                                                              TypeStamp
                                                                                                (implode
                                                                                                  (lit "Nptbase"))
                                                                                                171 30)
                                                                                            (write_cons
                                                                                              (implode (lit "Nptype"))
                                                                                              (0,
                                                                                                TypeStamp
                                                                                                  (implode
                                                                                                    (lit "Nptype"))
                                                                                                  171 29)
                                                                                              (write_cons
                                                                                                (implode (lit "Npapp"))
                                                                                                (0,
                                                                                                  TypeStamp
                                                                                                    (implode
                                                                                                      (lit "Npapp"))
                                                                                                    171 28)
                                                                                                (write_cons
                                                                                                  (implode (lit "Npas"))
                                                                                                  (0,
                                                                                                    TypeStamp
                                                                                                      (implode
                                                                                                        (lit "Npas"))
                                                                                                      171 27)
                                                                                                  (write_cons
                                                                                                    (implode
                                                                                                      (lit "Npattern"))
                                                                                                    (0,
                                                                                                      TypeStamp
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Npattern"))
                                                                                                        171 26)
                                                                                                    (write_cons
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Npatternlist"))
                                                                                                      (0,
                                                                                                        TypeStamp
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Npatternlist"))
                                                                                                          171 25)
                                                                                                      (write_cons
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Npbase"))
                                                                                                        (0,
                                                                                                          TypeStamp
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Npbase"))
                                                                                                            171 24)
                                                                                                        (write_cons
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Npbaselist1"))
                                                                                                          (0,
                                                                                                            TypeStamp
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Npbaselist1"))
                                                                                                              171 23)
                                                                                                          (write_cons
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Npcons"))
                                                                                                            (0,
                                                                                                              TypeStamp
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Npcons"))
                                                                                                                171 22)
                                                                                                            (write_cons
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Nptuple"))
                                                                                                              (0,
                                                                                                                TypeStamp
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Nptuple"))
                                                                                                                  171
                                                                                                                  21)
                                                                                                              (write_cons
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Nrelops"))
                                                                                                                (0,
                                                                                                                  TypeStamp
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Nrelops"))
                                                                                                                    171
                                                                                                                    20)
                                                                                                                (write_cons
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Nsignaturevalue"))
                                                                                                                  (0,
                                                                                                                    TypeStamp
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Nsignaturevalue"))
                                                                                                                      171
                                                                                                                      19)
                                                                                                                  (write_cons
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Nspecline"))
                                                                                                                    (0,
                                                                                                                      TypeStamp
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Nspecline"))
                                                                                                                        171
                                                                                                                        18)
                                                                                                                    (write_cons
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Nspeclinelist"))
                                                                                                                      (0,
                                                                                                                        TypeStamp
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Nspeclinelist"))
                                                                                                                          171
                                                                                                                          17)
                                                                                                                      (write_cons
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Nstructname"))
                                                                                                                        (0,
                                                                                                                          TypeStamp
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Nstructname"))
                                                                                                                            171
                                                                                                                            16)
                                                                                                                        (write_cons
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Nstructure"))
                                                                                                                          (0,
                                                                                                                            TypeStamp
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Nstructure"))
                                                                                                                              171
                                                                                                                              15)
                                                                                                                          (write_cons
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Ntbase"))
                                                                                                                            (0,
                                                                                                                              TypeStamp
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Ntbase"))
                                                                                                                                171
                                                                                                                                14)
                                                                                                                            (write_cons
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Ntbaselist"))
                                                                                                                              (0,
                                                                                                                                TypeStamp
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Ntbaselist"))
                                                                                                                                  171
                                                                                                                                  13)
                                                                                                                              (write_cons
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Ntopleveldecs"))
                                                                                                                                (0,
                                                                                                                                  TypeStamp
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Ntopleveldecs"))
                                                                                                                                    171
                                                                                                                                    12)
                                                                                                                                (write_cons
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Ntyop"))
                                                                                                                                  (0,
                                                                                                                                    TypeStamp
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Ntyop"))
                                                                                                                                      171
                                                                                                                                      11)
                                                                                                                                  (write_cons
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Ntyvarlist"))
                                                                                                                                    (0,
                                                                                                                                      TypeStamp
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Ntyvarlist"))
                                                                                                                                        171
                                                                                                                                        10)
                                                                                                                                    (write_cons
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Ntype"))
                                                                                                                                      (0,
                                                                                                                                        TypeStamp
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Ntype"))
                                                                                                                                          171
                                                                                                                                          9)
                                                                                                                                      (write_cons
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Ntypeabbrevdec"))
                                                                                                                                        (0,
                                                                                                                                          TypeStamp
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Ntypeabbrevdec"))
                                                                                                                                            171
                                                                                                                                            8)
                                                                                                                                        (write_cons
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Ntypedec"))
                                                                                                                                          (0,
                                                                                                                                            TypeStamp
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Ntypedec"))
                                                                                                                                              171
                                                                                                                                              7)
                                                                                                                                          (write_cons
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Ntypelist1"))
                                                                                                                                            (0,
                                                                                                                                              TypeStamp
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Ntypelist1"))
                                                                                                                                                171
                                                                                                                                                6)
                                                                                                                                            (write_cons
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Ntypelist2"))
                                                                                                                                              (0,
                                                                                                                                                TypeStamp
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "Ntypelist2"))
                                                                                                                                                  171
                                                                                                                                                  5)
                                                                                                                                              (write_cons
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Ntypename"))
                                                                                                                                                (0,
                                                                                                                                                  TypeStamp
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Ntypename"))
                                                                                                                                                    171
                                                                                                                                                    4)
                                                                                                                                                (write_cons
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "Ntyvarn"))
                                                                                                                                                  (0,
                                                                                                                                                    TypeStamp
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "Ntyvarn"))
                                                                                                                                                      171
                                                                                                                                                      3)
                                                                                                                                                  (write_cons
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Nuqconstructorname"))
                                                                                                                                                    (0,
                                                                                                                                                      TypeStamp
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Nuqconstructorname"))
                                                                                                                                                        171
                                                                                                                                                        2)
                                                                                                                                                    (write_cons
                                                                                                                                                      (implode
                                                                                                                                                        (lit
                                                                                                                                                          "Nuqtyop"))
                                                                                                                                                      (0,
                                                                                                                                                        TypeStamp
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "Nuqtyop"))
                                                                                                                                                          171
                                                                                                                                                          1)
                                                                                                                                                      (write_cons
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Nv"))
                                                                                                                                                        (0,
                                                                                                                                                          TypeStamp
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Nv"))
                                                                                                                                                            171
                                                                                                                                                            0)
                                                                                                                                                        empty_env))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: validaddsym_v =
  Closure (merge_env parserProg_env (merge_env lexerProg_env_24 init_env)) «v1»
    (Log Orelse
       (If (App Equality [Var (Short «v1»); Con (SOME (Short «[]»)) []])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
          (Log Orelse
             (App (Test Equal CharT) [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)]; Lit (Char #"+")])
             (Log Orelse
                (App (Test Equal CharT) [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)]; Lit (Char #"-")])
                (App (Test Equal CharT) [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)]; Lit (Char #"^")]))))
       (Log Andalso
          (App (Test (Compare Leq) IntT)
             [Lit (IntLit 2); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]])
          (App (Test Equal CharT) [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)]; Lit (Char #"|")]))) -/
def validaddsym_v : v :=
  Closure (merge_env parserProg_env (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Log Orelse
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []])
        (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
        (Log Orelse
          (App (Test ast.Equal CharT)
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Lit (ast.Char (CHR 43))])
          (Log Orelse
            (App (Test ast.Equal CharT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Lit (ast.Char (CHR 45))])
            (App (Test ast.Equal CharT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Lit (ast.Char (CHR 94))]))))
      (Log Andalso
        (App (Test (Compare Leq) IntT)
          [Lit (IntLit (int_of_num 2)),
            App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                Ident («namespace».Short (implode (lit "v1")))]])
        (App (Test ast.Equal CharT)
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                Ident («namespace».Short (implode (lit "v1")))],
            Lit (ast.Char (CHR 124))])))

/- HOL4: parserProg_env_0 = write «validaddsym» validaddsym_v parserProg_env -/
def parserProg_env_0 : sem_env v := write (implode (lit "validaddsym")) validaddsym_v parserProg_env

/- HOL4: maybe_handleref_v =
  Closure (merge_env parserProg_env_0 (merge_env lexerProg_env_24 init_env)) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Var (Short «v18»));
        (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],Var (Short «v18»));
        (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Var (Short «v18»));
        (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v12»; Pvar «v11»],
         Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v18»));
            (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
             Mat (Var (Short «v12»))
               [(Pcon (SOME (Short «None»)) [],Var (Short «v18»));
                (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                 Mat (Var (Short «v8»))
                   [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v5»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «[]»)) [],
                         If (App (Test Equal StrT) [Var (Short «v5»); Lit (StrLit «Ref»)])
                           (Con (SOME (Long «Ast» (Short «Pref»))) [Var (Short «v10»)]) (Var (Short «v18»)));
                        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],Var (Short «v18»))]);
                    (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v7»; Pvar «v6»],Var (Short «v18»))])])]);
        (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v13»],Var (Short «v18»));
        (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v15»; Pvar «v14»],Var (Short «v18»));
        (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v17»; Pvar «v16»],Var (Short «v18»))]) -/
def maybe_handleref_v : v :=
  Closure (merge_env parserProg_env_0 (merge_env lexerProg_env_24 init_env)) (implode (lit "v18"))
    (Mat (Ident («namespace».Short (implode (lit "v18"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
          Ident («namespace».Short (implode (lit "v18")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
            [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v18")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
            [Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v18")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v18")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Ident («namespace».Short (implode (lit "v18")))),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  If
                                    (App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Lit (StrLit (implode (lit "Ref")))])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Pref")))))
                                      [Ident («namespace».Short (implode (lit "v10")))])
                                    (Ident («namespace».Short (implode (lit "v18"))))),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Ident («namespace».Short (implode (lit "v18"))))]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                            Ident («namespace».Short (implode (lit "v18"))))])])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
            [Pvar (implode (lit "v13"))],
          Ident («namespace».Short (implode (lit "v18")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Ident («namespace».Short (implode (lit "v18")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Ident («namespace».Short (implode (lit "v18"))))])

/- HOL4: parserProg_env_1 = write «maybe_handleref» maybe_handleref_v parserProg_env_0 -/
def parserProg_env_1 : sem_env v := write (implode (lit "maybe_handleref")) maybe_handleref_v parserProg_env_0

/- HOL4: option_choice_v =
  Closure (merge_env parserProg_env_1 (merge_env lexerProg_env_24 init_env)) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])])) -/
def option_choice_v : v :=
  Closure (merge_env parserProg_env_1 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: parserProg_env_2 = write «option_choice» option_choice_v parserProg_env_1 -/
def parserProg_env_2 : sem_env v := write (implode (lit "option_choice")) option_choice_v parserProg_env_1

/- HOL4: destlf_v =
  Closure (merge_env parserProg_env_2 (merge_env lexerProg_env_24 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v3»],
         Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v2»)])]);
        (Pcon (SOME (Short «Nd»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])]) -/
def destlf_v : v :=
  Closure (merge_env parserProg_env_2 (merge_env lexerProg_env_24 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Ident («namespace».Short (implode (lit "v2")))])]),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_3 = write «destlf» destlf_v parserProg_env_2 -/
def parserProg_env_3 : sem_env v := write (implode (lit "destlf")) destlf_v parserProg_env_2

/- HOL4: desttok_v =
  Closure (merge_env parserProg_env_3 (merge_env lexerProg_env_24 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tok»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)]);
        (Pcon (SOME (Short «Nt»)) [Pvar «v2»],Con (SOME (Short «None»)) [])]) -/
def desttok_v : v :=
  Closure (merge_env parserProg_env_3 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tok")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Nt")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_4 = write «desttok» desttok_v parserProg_env_3 -/
def parserProg_env_4 : sem_env v := write (implode (lit "desttok")) desttok_v parserProg_env_3

/- HOL4: destalphat_v =
  Closure (merge_env parserProg_env_4 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «Some»)) [Var (Short «v9»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destalphat_v : v :=
  Closure (merge_env parserProg_env_4 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v9")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_5 = write «destalphat» destalphat_v parserProg_env_4 -/
def parserProg_env_5 : sem_env v := write (implode (lit "destalphat")) destalphat_v parserProg_env_4

/- HOL4: ptree_structname_v =
  Closure (merge_env parserProg_env_5 (merge_env lexerProg_env_24 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v9»; Pvar «v8»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v9»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nstructname»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat
                      (Mat (App Opapp [Var (Short «destlf»); Var (Short «v7»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v2»],App Opapp [Var (Short «desttok»); Var (Short «v2»)])])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],App Opapp [Var (Short «destalphat»); Var (Short «v3»)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_structname_v : v :=
  Closure (merge_env parserProg_env_5 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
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
                      [Con (some («namespace».Short (implode (lit "Nstructname")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "destlf"))),
                                Ident («namespace».Short (implode (lit "v7")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "desttok"))),
                                    Ident («namespace».Short (implode (lit "v2")))])])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "destalphat"))),
                                  Ident («namespace».Short (implode (lit "v3")))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_6 = write «ptree_structname» ptree_structname_v parserProg_env_5 -/
def parserProg_env_6 : sem_env v :=
  write (implode (lit "ptree_structname")) ptree_structname_v parserProg_env_5

/- HOL4: destlongidt_v =
  Closure (merge_env parserProg_env_6 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v12»); Var (Short «v11»)]]);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destlongidt_v : v :=
  Closure (merge_env parserProg_env_6 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_7 = write «destlongidt» destlongidt_v parserProg_env_6 -/
def parserProg_env_7 : sem_env v := write (implode (lit "destlongidt")) destlongidt_v parserProg_env_6

/- HOL4: path_to_mods_v =
  Recclosure (merge_env parserProg_env_7 (merge_env lexerProg_env_24 init_env))
    [(«path_to_mods»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Long «lexerProg» (Short «Mod»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v2»); App Opapp [Var (Short «path_to_mods»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «lexerProg» (Short «End»))) [],Con (SOME (Short «[]»)) [])])] «path_to_mods» -/
def path_to_mods_v : v :=
  Recclosure (merge_env parserProg_env_7 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "path_to_mods"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Mod")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "path_to_mods"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "End"))))) [],
              Con (some («namespace».Short (implode (lit "[]")))) [])])]
    (implode (lit "path_to_mods"))

/- HOL4: parserProg_env_8 = write «path_to_mods» path_to_mods_v parserProg_env_7 -/
def parserProg_env_8 : sem_env v := write (implode (lit "path_to_mods")) path_to_mods_v parserProg_env_7

/- HOL4: ptree_modpath_v =
  Closure (merge_env parserProg_env_8 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nmodpath»)) []]]]) (Con (SOME (Short «None»)) [])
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
                                Fun «v2» (Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []])];
                             App Opapp [Var (Short «ptree_structname»); Var (Short «v11»)]]];
                       Mat
                         (Mat (App Opapp [Var (Short «destlf»); Var (Short «v11»)])
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pvar «v3»],App Opapp [Var (Short «desttok»); Var (Short «v3»)])])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                           Mat (App Opapp [Var (Short «destlongidt»); Var (Short «v7»)])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                               Mat (Var (Short «v6»))
                                 [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                   Con (SOME (Short «Some»))
                                     [App ListAppend
                                        [App Opapp [Var (Short «path_to_mods»); Var (Short «v5»)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])])])]]);
                   (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_modpath_v : v :=
  Closure (merge_env parserProg_env_8 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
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
                      [Con (some («namespace».Short (implode (lit "Nmodpath")))) []]]])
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
                                      [Ident («namespace».Short (implode (lit "ptree_structname"))),
                                        Ident («namespace».Short (implode (lit "v11")))]]],
                            Mat
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "destlf"))),
                                    Ident («namespace».Short (implode (lit "v11")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "desttok"))),
                                        Ident («namespace».Short (implode (lit "v3")))])])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "destlongidt"))),
                                        Ident («namespace».Short (implode (lit "v7")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v6"))],
                                        Mat (Ident («namespace».Short (implode (lit "v6"))))
                                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [App ListAppend
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "path_to_mods"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]]])])])]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_9 = write «ptree_modpath» ptree_modpath_v parserProg_env_8 -/
def parserProg_env_9 : sem_env v := write (implode (lit "ptree_modpath")) ptree_modpath_v parserProg_env_8

/- HOL4: parserProg_env_10 =
  write_cons «Letopen» (2,TypeStamp «Letopen» 172 2)
    (write_cons «Letfun» (1,TypeStamp «Letfun» 172 1)
       (write_cons «Letval» (2,TypeStamp «Letval» 172 0) parserProg_env_9)) -/
def parserProg_env_10 : sem_env v :=
  write_cons (implode (lit "Letopen")) (2, TypeStamp (implode (lit "Letopen")) 172 2)
    (write_cons (implode (lit "Letfun")) (1, TypeStamp (implode (lit "Letfun")) 172 1)
      (write_cons (implode (lit "Letval")) (2, TypeStamp (implode (lit "Letval")) 172 0) parserProg_env_9))

/- HOL4: destintt_v =
  Closure (merge_env parserProg_env_10 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Intt»))) [Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v2»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Hexintt»))) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destintt_v : v :=
  Closure (merge_env parserProg_env_10 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_11 = write «destintt» destintt_v parserProg_env_10 -/
def parserProg_env_11 : sem_env v := write (implode (lit "destintt")) destintt_v parserProg_env_10

/- HOL4: destchart_v =
  Closure (merge_env parserProg_env_11 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],Con (SOME (Short «Some»)) [Var (Short «v7»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destchart_v : v :=
  Closure (merge_env parserProg_env_11 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v7")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_12 = write «destchart» destchart_v parserProg_env_11 -/
def parserProg_env_12 : sem_env v := write (implode (lit "destchart")) destchart_v parserProg_env_11

/- HOL4: deststringt_v =
  Closure (merge_env parserProg_env_12 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],Con (SOME (Short «Some»)) [Var (Short «v6»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def deststringt_v : v :=
  Closure (merge_env parserProg_env_12 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v6")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_13 = write «deststringt» deststringt_v parserProg_env_12 -/
def parserProg_env_13 : sem_env v := write (implode (lit "deststringt")) deststringt_v parserProg_env_12

/- HOL4: destwordt_v =
  Closure (merge_env parserProg_env_13 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Wordt»))) [Pvar «v4»],Con (SOME (Short «Some»)) [Var (Short «v4»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Realt»))) [Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Stringt»))) [Pvar «v6»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Chart»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destwordt_v : v :=
  Closure (merge_env parserProg_env_13 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v4")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_14 = write «destwordt» destwordt_v parserProg_env_13 -/
def parserProg_env_14 : sem_env v := write (implode (lit "destwordt")) destwordt_v parserProg_env_13

/- HOL4: destffit_v =
  Closure (merge_env parserProg_env_14 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «Some»)) [Var (Short «v13»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destffit_v : v :=
  Closure (merge_env parserProg_env_14 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v13")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_15 = write «destffit» destffit_v parserProg_env_14 -/
def parserProg_env_15 : sem_env v := write (implode (lit "destffit")) destffit_v parserProg_env_14

/- HOL4: ptree_eliteral_v =
  Closure (merge_env parserProg_env_15 (merge_env lexerProg_env_24 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v10»; Pvar «v9»],
         If
           (Log Andalso
              (App (Test Equal IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)]; Lit (IntLit 1)])
              (App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v10»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Neliteral»)) []]]))
           (Mat (App Opapp [Var (Short «destlf»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v9»)]])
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
                                App Opapp
                                  [App Opapp
                                     [Var (Short «option_choice»);
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «option_choice»);
                                            Mat (App Opapp [Var (Short «destintt»); Var (Short «v7»)])
                                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                               (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                                Con (SOME (Short «Some»))
                                                  [Con (SOME (Long «Ast» (Short «Lit»)))
                                                     [Con (SOME (Long «Ast» (Short «Intlit»))) [Var (Short «v2»)]]])]];
                                         Mat (App Opapp [Var (Short «destchart»); Var (Short «v7»)])
                                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                            (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                             Con (SOME (Short «Some»))
                                               [Con (SOME (Long «Ast» (Short «Lit»)))
                                                  [Con (SOME (Long «Ast» (Short «Char»))) [Var (Short «v3»)]]])]]];
                                   Mat (App Opapp [Var (Short «deststringt»); Var (Short «v7»)])
                                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                      (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                       Con (SOME (Short «Some»))
                                         [Con (SOME (Long «Ast» (Short «Lit»)))
                                            [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v4»)]]])]]];
                             Mat (App Opapp [Var (Short «destwordt»); Var (Short «v7»)])
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                 Con (SOME (Short «Some»))
                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                      [Con (SOME (Long «Ast» (Short «Word64»)))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]]])]]];
                       Mat (App Opapp [Var (Short «destffit»); Var (Short «v7»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Long «Ast» (Short «App»)))
                                [Con (SOME (Long «Ast» (Short «Ffi»))) [Var (Short «v6»)]; Con (SOME (Short «[]»)) []]])]])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_eliteral_v : v :=
  Closure (merge_env parserProg_env_15 (merge_env lexerProg_env_24 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          If
            (Log Andalso
              (App (Test ast.Equal IntT)
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                      Ident («namespace».Short (implode (lit "v9")))],
                  Lit (IntLit (int_of_num 1))])
              (App Equality
                [App Opapp
                    [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v10")))],
                  Con (some («namespace».Short (implode (lit "Inl"))))
                    [Con (some («namespace».Short (implode (lit "Neliteral")))) []]]))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "destlf"))),
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                      Ident («namespace».Short (implode (lit "v9")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "desttok"))),
                        Ident («namespace».Short (implode (lit "v8")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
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
                                                      [Ident («namespace».Short (implode (lit "option_choice"))),
                                                        Mat
                                                          (App Opapp
                                                            [Ident («namespace».Short (implode (lit "destintt"))),
                                                              Ident («namespace».Short (implode (lit "v7")))])
                                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                              Con (some («namespace».Short (implode (lit "None")))) []),
                                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                [Pvar (implode (lit "v2"))],
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lit")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intlit")))))
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v2")))]]])]],
                                                    Mat
                                                      (App Opapp
                                                        [Ident («namespace».Short (implode (lit "destchart"))),
                                                          Ident («namespace».Short (implode (lit "v7")))])
                                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [Pvar (implode (lit "v3"))],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lit")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Char")))))
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "v3")))]]])]]],
                                            Mat
                                              (App Opapp
                                                [Ident («namespace».Short (implode (lit "deststringt"))),
                                                  Ident («namespace».Short (implode (lit "v7")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v4"))],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lit")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Strlit")))))
                                                            [Ident («namespace».Short (implode (lit "v4")))]]])]]],
                                    Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "destwordt"))),
                                          Ident («namespace».Short (implode (lit "v7")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "None")))) []),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v5"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Lit")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Word64")))))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v5")))]]]])]]],
                            Mat
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "destffit"))),
                                  Ident («namespace».Short (implode (lit "v7")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Ffi")))))
                                            [Ident («namespace».Short (implode (lit "v6")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_16 = write «ptree_eliteral» ptree_eliteral_v parserProg_env_15 -/
def parserProg_env_16 : sem_env v := write (implode (lit "ptree_eliteral")) ptree_eliteral_v parserProg_env_15

/- HOL4: destsymbolt_v =
  Closure (merge_env parserProg_env_16 (merge_env lexerProg_env_24 init_env)) «v15»
    (Mat (Var (Short «v15»))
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
        (Pcon (SOME (Long «lexerProg» (Short «Tyvart»))) [Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Alphat»))) [Pvar «v9»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Symbolt»))) [Pvar «v10»],Con (SOME (Short «Some»)) [Var (Short «v10»)]);
        (Pcon (SOME (Long «lexerProg» (Short «Longidt»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Ffit»))) [Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «lexerProg» (Short «Replidt»))) [Pvar «v14»],Con (SOME (Short «None»)) [])]) -/
def destsymbolt_v : v :=
  Closure (merge_env parserProg_env_16 (merge_env lexerProg_env_24 init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whitespacet")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Newlinet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lexerrort"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hasht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rpart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Start"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Commat"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Arrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Dotst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Colont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sealt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Semicolont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Equalst"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Darrowt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbrackt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Underbart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Bart"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rbracet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Andalsot"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ast"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Caset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Datatypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Elset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Endt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Eqtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Exceptiont"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Fnt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Funt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Handlet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ift"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Int"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Includet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Lett"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Localt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Oft"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Opent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Orelset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Raiset"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Rect"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sharingt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Sigt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Signaturet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Structuret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Thent"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Typet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Valt"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wheret"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Whilet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Witht"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Withtypet"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Intt")))))
            [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Hexintt")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Realt")))))
            [Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Stringt")))))
            [Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Chart")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Tyvart")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Alphat")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Symbolt")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v10")))]),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Longidt")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Ffit")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Replidt")))))
            [Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: parserProg_env_17 = write «destsymbolt» destsymbolt_v parserProg_env_16 -/
def parserProg_env_17 : sem_env v := write (implode (lit "destsymbolt")) destsymbolt_v parserProg_env_16

/- HOL4: ptree_v_v =
  Closure (merge_env parserProg_env_17 (merge_env lexerProg_env_24 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v9»; Pvar «v8»],
         If
           (App Equality
              [App Opapp [Var (Short «fst»); Var (Short «v9»)]; Con (SOME (Short «Inl»)) [Con (SOME (Short «Nv»)) []]])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat
                      (Mat (App Opapp [Var (Short «destlf»); Var (Short «v7»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v2»],App Opapp [Var (Short «desttok»); Var (Short «v2»)])])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                        App Opapp
                          [App Opapp
                             [Var (Short «option_choice»); App Opapp [Var (Short «destalphat»); Var (Short «v3»)]];
                           App Opapp [Var (Short «destsymbolt»); Var (Short «v3»)]])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])])
           (Con (SOME (Short «None»)) []))]) -/
def ptree_v_v : v :=
  Closure (merge_env parserProg_env_17 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          If
            (App Equality
              [App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v9")))],
                Con (some («namespace».Short (implode (lit "Inl"))))
                  [Con (some («namespace».Short (implode (lit "Nv")))) []]])
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "destlf"))),
                                Ident («namespace».Short (implode (lit "v7")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "desttok"))),
                                    Ident («namespace».Short (implode (lit "v2")))])])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "option_choice"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "destalphat"))),
                                          Ident («namespace».Short (implode (lit "v3")))]],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "destsymbolt"))),
                                      Ident («namespace».Short (implode (lit "v3")))]])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])])
            (Con (some («namespace».Short (implode (lit "None")))) []))])

/- HOL4: parserProg_env_18 = write «ptree_v» ptree_v_v parserProg_env_17 -/
def parserProg_env_18 : sem_env v := write (implode (lit "ptree_v")) ptree_v_v parserProg_env_17

/- HOL4: long_short_v =
  Recclosure (merge_env parserProg_env_18 (merge_env lexerProg_env_24 init_env))
    [(«long_short»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Long «lexerProg» (Short «Mod»))) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Long»)))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «long_short»); Var (Short «v1»)]; Var (Short «v4»)]]);
            (Pcon (SOME (Long «lexerProg» (Short «End»))) [],Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v4»)])]))]
    «long_short» -/
def long_short_v : v :=
  Recclosure (merge_env parserProg_env_18 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "long_short"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "Mod")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "long_short"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Long (implode (lit "lexerProg")) («namespace».Short (implode (lit "End"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [Ident («namespace».Short (implode (lit "v4")))])]))]
    (implode (lit "long_short"))

/- HOL4: parserProg_env_19 = write «long_short» long_short_v parserProg_env_18 -/
def parserProg_env_19 : sem_env v := write (implode (lit "long_short")) long_short_v parserProg_env_18

/- HOL4: ptree_fqv_v =
  Closure (merge_env parserProg_env_19 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nfqv»)) []]]]) (Con (SOME (Short «None»)) [])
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
                                Fun «v2» (Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)])];
                             App Opapp [Var (Short «ptree_v»); Var (Short «v11»)]]];
                       Mat
                         (Mat
                            (Mat (App Opapp [Var (Short «destlf»); Var (Short «v11»)])
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 App Opapp [Var (Short «desttok»); Var (Short «v3»)])])
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                              App Opapp [Var (Short «destlongidt»); Var (Short «v4»)])])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                           Mat (Var (Short «v7»))
                             [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                               Con (SOME (Short «Some»))
                                 [App Opapp [App Opapp [Var (Short «long_short»); Var (Short «v6»)]; Var (Short «v5»)]])])]]);
                   (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_fqv_v : v :=
  Closure (merge_env parserProg_env_19 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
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
                      [Con (some («namespace».Short (implode (lit "Nfqv")))) []]]])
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
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Option"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v2"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Ident («namespace».Short (implode (lit "v2")))])],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "ptree_v"))),
                                        Ident («namespace».Short (implode (lit "v11")))]]],
                            Mat
                              (Mat
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "destlf"))),
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "desttok"))),
                                          Ident («namespace».Short (implode (lit "v3")))])])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "destlongidt"))),
                                        Ident («namespace».Short (implode (lit "v4")))])])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "long_short"))),
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                Ident («namespace».Short (implode (lit "v5")))]])])]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_20 = write «ptree_fqv» ptree_fqv_v parserProg_env_19 -/
def parserProg_env_20 : sem_env v := write (implode (lit "ptree_fqv")) ptree_fqv_v parserProg_env_19

/- HOL4: ptree_uqconstructorname_v =
  Closure (merge_env parserProg_env_20 (merge_env lexerProg_env_24 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v9»; Pvar «v8»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v9»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nuqconstructorname»)) []]]])
           (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v6»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat
                      (Mat (App Opapp [Var (Short «destlf»); Var (Short «v7»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v2»],App Opapp [Var (Short «desttok»); Var (Short «v2»)])])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],App Opapp [Var (Short «destalphat»); Var (Short «v3»)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_uqconstructorname_v : v :=
  Closure (merge_env parserProg_env_20 (merge_env lexerProg_env_24 init_env)) (implode (lit "v10"))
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
                      [Con (some («namespace».Short (implode (lit "Nuqconstructorname")))) []]]])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat
                          (Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "destlf"))),
                                Ident («namespace».Short (implode (lit "v7")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "desttok"))),
                                    Ident («namespace».Short (implode (lit "v2")))])])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "destalphat"))),
                                  Ident («namespace».Short (implode (lit "v3")))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_21 = write «ptree_uqconstructorname» ptree_uqconstructorname_v parserProg_env_20 -/
def parserProg_env_21 : sem_env v :=
  write (implode (lit "ptree_uqconstructorname")) ptree_uqconstructorname_v parserProg_env_20

/- HOL4: ptree_constructorname_v =
  Closure (merge_env parserProg_env_21 (merge_env lexerProg_env_24 init_env)) «v14»
    (Mat (Var (Short «v14»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Nd»)) [Pvar «v13»; Pvar «v12»],
         If
           (App (Arith Not BoolT)
              [App Equality
                 [App Opapp [Var (Short «fst»); Var (Short «v13»)];
                  Con (SOME (Short «Inl»)) [Con (SOME (Short «Nconstructorname»)) []]]]) (Con (SOME (Short «None»)) [])
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [App Opapp
                         [Var (Short «option_choice»);
                          Mat (App Opapp [Var (Short «ptree_uqconstructorname»); Var (Short «v11»)])
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                              Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]])]];
                       Mat
                         (Mat
                            (Mat (App Opapp [Var (Short «destlf»); Var (Short «v11»)])
                               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 App Opapp [Var (Short «desttok»); Var (Short «v3»)])])
                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                             (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                              App Opapp [Var (Short «destlongidt»); Var (Short «v4»)])])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                           Mat (Var (Short «v7»))
                             [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                               Con (SOME (Short «Some»))
                                 [App Opapp [App Opapp [Var (Short «long_short»); Var (Short «v6»)]; Var (Short «v5»)]])])]]);
                   (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) [])])]))]) -/
def ptree_constructorname_v : v :=
  Closure (merge_env parserProg_env_21 (merge_env lexerProg_env_24 init_env)) (implode (lit "v14"))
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
                      [Con (some («namespace».Short (implode (lit "Nconstructorname")))) []]]])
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
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "ptree_uqconstructorname"))),
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Ident («namespace».Short (implode (lit "v2")))]])]],
                            Mat
                              (Mat
                                (Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "destlf"))),
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "desttok"))),
                                          Ident («namespace».Short (implode (lit "v3")))])])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "destlongidt"))),
                                        Ident («namespace».Short (implode (lit "v4")))])])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "long_short"))),
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                Ident («namespace».Short (implode (lit "v5")))]])])]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])])]))])

/- HOL4: parserProg_env_22 = write «ptree_constructorname» ptree_constructorname_v parserProg_env_21 -/
def parserProg_env_22 : sem_env v :=
  write (implode (lit "ptree_constructorname")) ptree_constructorname_v parserProg_env_21

/- HOL4: tokcheck_v =
  Closure (merge_env parserProg_env_22 (merge_env lexerProg_env_24 init_env)) «v2»
    (Fun «v3»
       (App Equality
          [Mat (App Opapp [Var (Short «destlf»); Var (Short «v2»)])
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «desttok»); Var (Short «v1»)])];
           Con (SOME (Short «Some»)) [Var (Short «v3»)]])) -/
def tokcheck_v : v :=
  Closure (merge_env parserProg_env_22 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (App Equality
        [Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "destlf"))), Ident («namespace».Short (implode (lit "v2")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "desttok"))),
                    Ident («namespace».Short (implode (lit "v1")))])],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]]))

/- HOL4: parserProg_env_23 = write «tokcheck» tokcheck_v parserProg_env_22 -/
def parserProg_env_23 : sem_env v := write (implode (lit "tokcheck")) tokcheck_v parserProg_env_22

/- HOL4: tokcheckl_v =
  Recclosure (merge_env parserProg_env_23 (merge_env lexerProg_env_24 init_env))
    [(«tokcheckl»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 Log Andalso (App Opapp [App Opapp [Var (Short «tokcheck»); Var (Short «v6»)]; Var (Short «v4»)])
                   (App Opapp [App Opapp [Var (Short «tokcheckl»); Var (Short «v5»)]; Var (Short «v3»)]))])]))]
    «tokcheckl» -/
def tokcheckl_v : v :=
  Recclosure (merge_env parserProg_env_23 (merge_env lexerProg_env_24 init_env))
    [(implode (lit "tokcheckl"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Log Andalso
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "tokcheck"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "tokcheckl"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v3")))]))])]))]
    (implode (lit "tokcheckl"))

/- HOL4: parserProg_env_24 = write «tokcheckl» tokcheckl_v parserProg_env_23 -/
def parserProg_env_24 : sem_env v := write (implode (lit "tokcheckl")) tokcheckl_v parserProg_env_23

/- HOL4: ifm_v =
  Closure (merge_env parserProg_env_24 (merge_env lexerProg_env_24 init_env)) «v2»
    (Fun «v4»
       (Fun «v3»
          (Mat (Var (Short «v2»))
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],If (Var (Short «v1»)) (Var (Short «v4»)) (Var (Short «v3»)))]))) -/
def ifm_v : v :=
  Closure (merge_env parserProg_env_24 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v2"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              If (Ident («namespace».Short (implode (lit "v1")))) (Ident («namespace».Short (implode (lit "v4"))))
                (Ident («namespace».Short (implode (lit "v3")))))])))

/- HOL4: parserProg_env_25 = write «ifm» ifm_v parserProg_env_24 -/
def parserProg_env_25 : sem_env v := write (implode (lit "ifm")) ifm_v parserProg_env_24

/- HOL4: issymbolicconstructor_v =
  Closure (merge_env parserProg_env_25 (merge_env lexerProg_env_24 init_env)) «v1»
    (Con (SOME (Short «Some»))
       [App Equality
          [Var (Short «v1»);
           Con (SOME (Short «::»))
             [Lit (Char #":"); Con (SOME (Short «::»)) [Lit (Char #":"); Con (SOME (Short «[]»)) []]]]]) -/
def issymbolicconstructor_v : v :=
  Closure (merge_env parserProg_env_25 (merge_env lexerProg_env_24 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Some"))))
      [App Equality
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (ast.Char (CHR 58)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 58)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: parserProg_env_26 = write «issymbolicconstructor» issymbolicconstructor_v parserProg_env_25 -/
def parserProg_env_26 : sem_env v :=
  write (implode (lit "issymbolicconstructor")) issymbolicconstructor_v parserProg_env_25

/- HOL4: ohd_v =
  Closure (merge_env parserProg_env_26 (merge_env lexerProg_env_24 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v2»)])]) -/
def ohd_v : v :=
  Closure (merge_env parserProg_env_26 (merge_env lexerProg_env_24 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v2")))])])

/- HOL4: parserProg_env_27 = write «ohd» ohd_v parserProg_env_26 -/
def parserProg_env_27 : sem_env v := write (implode (lit "ohd")) ohd_v parserProg_env_26

/- HOL4: isconstructor_v =
  Closure (merge_env parserProg_env_27 (merge_env lexerProg_env_24 init_env)) «v2»
    (App Opapp
       [App Opapp
          [App Opapp [Var (Short «ifm»); App Opapp [Var (Short «issymbolicconstructor»); Var (Short «v2»)]];
           Con (SOME (Short «Some»)) [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
        Con (SOME (Short «Some»))
          [Mat (App Opapp [Var (Short «ohd»); Var (Short «v2»)])
             [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],
               Log Andalso (App Opapp [Var (Long «Char» (Short «isAlpha»)); Var (Short «v1»)])
                 (App Opapp [Var (Long «Char» (Short «isUpper»)); Var (Short «v1»)]))]]]) -/
def isconstructor_v : v :=
  Closure (merge_env parserProg_env_27 (merge_env lexerProg_env_24 init_env)) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "ifm"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "issymbolicconstructor"))),
                    Ident («namespace».Short (implode (lit "v2")))]],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
        Con (some («namespace».Short (implode (lit "Some"))))
          [Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "ohd"))), Ident («namespace».Short (implode (lit "v2")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Log Andalso
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isAlpha")))),
                        Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isUpper")))),
                        Ident («namespace».Short (implode (lit "v1")))]))]]])

/- HOL4: parserProg_env_28 = write «isconstructor» isconstructor_v parserProg_env_27 -/
def parserProg_env_28 : sem_env v := write (implode (lit "isconstructor")) isconstructor_v parserProg_env_27

end parserProg
