import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FromCakeProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.LexerProg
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
import CakeML.Prelude.PatternMatches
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
import CakeML.Semantics.LexerFun
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Tokens
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg5
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace lexerProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality FromTo Fun Ident If Implode IntLit Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar Test arith exp lop op opb pat prim_type test)
open from_cakeProg (from_cakeProg_env_206)
open hol_baseProg (LOCATION_LOCN_TYPE)
open lexer_fun (CharS ErrorS FFIS LongS NumberS OtherS StringS WordS init_loc symbol)
open location (locn)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (CHAR INT LIST_TYPE NUM STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open tokens (AlphaT AndT AndalsoT ArrowT AsT BarT CaseT ColonT CommaT DarrowT DatatypeT DotsT ElseT End EndT EqtypeT EqualsT ExceptionT FFIT FnT FunT HandleT HashT HexintT IfT InT IncludeT LbraceT LbrackT LetT LexErrorT LocalT LongidT LparT NewlineT OfT OpT OpenT OrelseT REPLIDT RaiseT RbraceT RbrackT RealT RecT RparT SealT SemicolonT SharingT SigT SignatureT StarT StringT StructT StructureT SymbolT ThenT TypeT TyvarT UnderbarT ValT WhereT WhileT WhitespaceT WithT WithtypeT WordT path token)

/- HOL4: lexerProg_env = write_cons «End» (0,TypeStamp «End» 168 1) (write_cons «Mod» (2,TypeStamp «Mod» 168 0) empty_env) -/
def lexerProg_env : sem_env v :=
  write_cons (implode (lit "End")) (0, TypeStamp (implode (lit "End")) 168 1)
    (write_cons (implode (lit "Mod")) (2, TypeStamp (implode (lit "Mod")) 168 0) empty_env)

/- HOL4: lexerProg_env_0 =
  write_cons «Replidt» (1,TypeStamp «Replidt» 169 67)
    (write_cons «Ffit» (1,TypeStamp «Ffit» 169 66)
       (write_cons «Longidt» (2,TypeStamp «Longidt» 169 65)
          (write_cons «Symbolt» (1,TypeStamp «Symbolt» 169 64)
             (write_cons «Alphat» (1,TypeStamp «Alphat» 169 63)
                (write_cons «Tyvart» (1,TypeStamp «Tyvart» 169 62)
                   (write_cons «Chart» (1,TypeStamp «Chart» 169 61)
                      (write_cons «Stringt» (1,TypeStamp «Stringt» 169 60)
                         (write_cons «Realt» (1,TypeStamp «Realt» 169 59)
                            (write_cons «Wordt» (1,TypeStamp «Wordt» 169 58)
                               (write_cons «Hexintt» (1,TypeStamp «Hexintt» 169 57)
                                  (write_cons «Intt» (1,TypeStamp «Intt» 169 56)
                                     (write_cons «Withtypet» (0,TypeStamp «Withtypet» 169 55)
                                        (write_cons «Witht» (0,TypeStamp «Witht» 169 54)
                                           (write_cons «Whilet» (0,TypeStamp «Whilet» 169 53)
                                              (write_cons «Wheret» (0,TypeStamp «Wheret» 169 52)
                                                 (write_cons «Valt» (0,TypeStamp «Valt» 169 51)
                                                    (write_cons «Typet» (0,TypeStamp «Typet» 169 50)
                                                       (write_cons «Thent» (0,TypeStamp «Thent» 169 49)
                                                          (write_cons «Structuret» (0,TypeStamp «Structuret» 169 48)
                                                             (write_cons «Structt» (0,TypeStamp «Structt» 169 47)
                                                                (write_cons «Signaturet»
                                                                   (0,TypeStamp «Signaturet» 169 46)
                                                                   (write_cons «Sigt» (0,TypeStamp «Sigt» 169 45)
                                                                      (write_cons «Sharingt»
                                                                         (0,TypeStamp «Sharingt» 169 44)
                                                                         (write_cons «Rect» (0,TypeStamp «Rect» 169 43)
                                                                            (write_cons «Raiset»
                                                                               (0,TypeStamp «Raiset» 169 42)
                                                                               (write_cons «Orelset»
                                                                                  (0,TypeStamp «Orelset» 169 41)
                                                                                  (write_cons «Opent»
                                                                                     (0,TypeStamp «Opent» 169 40)
                                                                                     (write_cons «Opt»
                                                                                        (0,TypeStamp «Opt» 169 39)
                                                                                        (write_cons «Oft»
                                                                                           (0,TypeStamp «Oft» 169 38)
                                                                                           (write_cons «Localt»
                                                                                              (0,
                                                                                               TypeStamp «Localt» 169 37)
                                                                                              (write_cons «Lett»
                                                                                                 (0,
                                                                                                  TypeStamp «Lett» 169
                                                                                                    36)
                                                                                                 (write_cons «Includet»
                                                                                                    (0,
                                                                                                     TypeStamp
                                                                                                       «Includet» 169 35)
                                                                                                    (write_cons «Int»
                                                                                                       (0,
                                                                                                        TypeStamp «Int»
                                                                                                          169 34)
                                                                                                       (write_cons «Ift»
                                                                                                          (0,
                                                                                                           TypeStamp
                                                                                                             «Ift» 169
                                                                                                             33)
                                                                                                          (write_cons
                                                                                                             «Handlet»
                                                                                                             (0,
                                                                                                              TypeStamp
                                                                                                                «Handlet»
                                                                                                                169 32)
                                                                                                             (write_cons
                                                                                                                «Funt»
                                                                                                                (0,
                                                                                                                 TypeStamp
                                                                                                                   «Funt»
                                                                                                                   169
                                                                                                                   31)
                                                                                                                (write_cons
                                                                                                                   «Fnt»
                                                                                                                   (0,
                                                                                                                    TypeStamp
                                                                                                                      «Fnt»
                                                                                                                      169
                                                                                                                      30)
                                                                                                                   (write_cons
                                                                                                                      «Exceptiont»
                                                                                                                      (0,
                                                                                                                       TypeStamp
                                                                                                                         «Exceptiont»
                                                                                                                         169
                                                                                                                         29)
                                                                                                                      (write_cons
                                                                                                                         «Eqtypet»
                                                                                                                         (0,
                                                                                                                          TypeStamp
                                                                                                                            «Eqtypet»
                                                                                                                            169
                                                                                                                            28)
                                                                                                                         (write_cons
                                                                                                                            «Endt»
                                                                                                                            (0,
                                                                                                                             TypeStamp
                                                                                                                               «Endt»
                                                                                                                               169
                                                                                                                               27)
                                                                                                                            (write_cons
                                                                                                                               «Elset»
                                                                                                                               (0,
                                                                                                                                TypeStamp
                                                                                                                                  «Elset»
                                                                                                                                  169
                                                                                                                                  26)
                                                                                                                               (write_cons
                                                                                                                                  «Datatypet»
                                                                                                                                  (0,
                                                                                                                                   TypeStamp
                                                                                                                                     «Datatypet»
                                                                                                                                     169
                                                                                                                                     25)
                                                                                                                                  (write_cons
                                                                                                                                     «Caset»
                                                                                                                                     (0,
                                                                                                                                      TypeStamp
                                                                                                                                        «Caset»
                                                                                                                                        169
                                                                                                                                        24)
                                                                                                                                     (write_cons
                                                                                                                                        «Ast»
                                                                                                                                        (0,
                                                                                                                                         TypeStamp
                                                                                                                                           «Ast»
                                                                                                                                           169
                                                                                                                                           23)
                                                                                                                                        (write_cons
                                                                                                                                           «Andalsot»
                                                                                                                                           (0,
                                                                                                                                            TypeStamp
                                                                                                                                              «Andalsot»
                                                                                                                                              169
                                                                                                                                              22)
                                                                                                                                           (write_cons
                                                                                                                                              «Andt»
                                                                                                                                              (0,
                                                                                                                                               TypeStamp
                                                                                                                                                 «Andt»
                                                                                                                                                 169
                                                                                                                                                 21)
                                                                                                                                              (write_cons
                                                                                                                                                 «Rbracet»
                                                                                                                                                 (0,
                                                                                                                                                  TypeStamp
                                                                                                                                                    «Rbracet»
                                                                                                                                                    169
                                                                                                                                                    20)
                                                                                                                                                 (write_cons
                                                                                                                                                    «Bart»
                                                                                                                                                    (0,
                                                                                                                                                     TypeStamp
                                                                                                                                                       «Bart»
                                                                                                                                                       169
                                                                                                                                                       19)
                                                                                                                                                    (write_cons
                                                                                                                                                       «Lbracet»
                                                                                                                                                       (0,
                                                                                                                                                        TypeStamp
                                                                                                                                                          «Lbracet»
                                                                                                                                                          169
                                                                                                                                                          18)
                                                                                                                                                       (write_cons
                                                                                                                                                          «Underbart»
                                                                                                                                                          (0,
                                                                                                                                                           TypeStamp
                                                                                                                                                             «Underbart»
                                                                                                                                                             169
                                                                                                                                                             17)
                                                                                                                                                          (write_cons
                                                                                                                                                             «Rbrackt»
                                                                                                                                                             (0,
                                                                                                                                                              TypeStamp
                                                                                                                                                                «Rbrackt»
                                                                                                                                                                169
                                                                                                                                                                16)
                                                                                                                                                             (write_cons
                                                                                                                                                                «Lbrackt»
                                                                                                                                                                (0,
                                                                                                                                                                 TypeStamp
                                                                                                                                                                   «Lbrackt»
                                                                                                                                                                   169
                                                                                                                                                                   15)
                                                                                                                                                                (write_cons
                                                                                                                                                                   «Darrowt»
                                                                                                                                                                   (0,
                                                                                                                                                                    TypeStamp
                                                                                                                                                                      «Darrowt»
                                                                                                                                                                      169
                                                                                                                                                                      14)
                                                                                                                                                                   (write_cons
                                                                                                                                                                      «Equalst»
                                                                                                                                                                      (0,
                                                                                                                                                                       TypeStamp
                                                                                                                                                                         «Equalst»
                                                                                                                                                                         169
                                                                                                                                                                         13)
                                                                                                                                                                      (write_cons
                                                                                                                                                                         «Semicolont»
                                                                                                                                                                         (0,
                                                                                                                                                                          TypeStamp
                                                                                                                                                                            «Semicolont»
                                                                                                                                                                            169
                                                                                                                                                                            12)
                                                                                                                                                                         (write_cons
                                                                                                                                                                            «Sealt»
                                                                                                                                                                            (0,
                                                                                                                                                                             TypeStamp
                                                                                                                                                                               «Sealt»
                                                                                                                                                                               169
                                                                                                                                                                               11)
                                                                                                                                                                            (write_cons
                                                                                                                                                                               «Colont»
                                                                                                                                                                               (0,
                                                                                                                                                                                TypeStamp
                                                                                                                                                                                  «Colont»
                                                                                                                                                                                  169
                                                                                                                                                                                  10)
                                                                                                                                                                               (write_cons
                                                                                                                                                                                  «Dotst»
                                                                                                                                                                                  (0,
                                                                                                                                                                                   TypeStamp
                                                                                                                                                                                     «Dotst»
                                                                                                                                                                                     169
                                                                                                                                                                                     9)
                                                                                                                                                                                  (write_cons
                                                                                                                                                                                     «Arrowt»
                                                                                                                                                                                     (0,
                                                                                                                                                                                      TypeStamp
                                                                                                                                                                                        «Arrowt»
                                                                                                                                                                                        169
                                                                                                                                                                                        8)
                                                                                                                                                                                     (write_cons
                                                                                                                                                                                        «Commat»
                                                                                                                                                                                        (0,
                                                                                                                                                                                         TypeStamp
                                                                                                                                                                                           «Commat»
                                                                                                                                                                                           169
                                                                                                                                                                                           7)
                                                                                                                                                                                        (write_cons
                                                                                                                                                                                           «Start»
                                                                                                                                                                                           (0,
                                                                                                                                                                                            TypeStamp
                                                                                                                                                                                              «Start»
                                                                                                                                                                                              169
                                                                                                                                                                                              6)
                                                                                                                                                                                           (write_cons
                                                                                                                                                                                              «Rpart»
                                                                                                                                                                                              (0,
                                                                                                                                                                                               TypeStamp
                                                                                                                                                                                                 «Rpart»
                                                                                                                                                                                                 169
                                                                                                                                                                                                 5)
                                                                                                                                                                                              (write_cons
                                                                                                                                                                                                 «Lpart»
                                                                                                                                                                                                 (0,
                                                                                                                                                                                                  TypeStamp
                                                                                                                                                                                                    «Lpart»
                                                                                                                                                                                                    169
                                                                                                                                                                                                    4)
                                                                                                                                                                                                 (write_cons
                                                                                                                                                                                                    «Hasht»
                                                                                                                                                                                                    (0,
                                                                                                                                                                                                     TypeStamp
                                                                                                                                                                                                       «Hasht»
                                                                                                                                                                                                       169
                                                                                                                                                                                                       3)
                                                                                                                                                                                                    (write_cons
                                                                                                                                                                                                       «Lexerrort»
                                                                                                                                                                                                       (0,
                                                                                                                                                                                                        TypeStamp
                                                                                                                                                                                                          «Lexerrort»
                                                                                                                                                                                                          169
                                                                                                                                                                                                          2)
                                                                                                                                                                                                       (write_cons
                                                                                                                                                                                                          «Newlinet»
                                                                                                                                                                                                          (0,
                                                                                                                                                                                                           TypeStamp
                                                                                                                                                                                                             «Newlinet»
                                                                                                                                                                                                             169
                                                                                                                                                                                                             1)
                                                                                                                                                                                                          (write_cons
                                                                                                                                                                                                             «Whitespacet»
                                                                                                                                                                                                             (1,
                                                                                                                                                                                                              TypeStamp
                                                                                                                                                                                                                «Whitespacet»
                                                                                                                                                                                                                169
                                                                                                                                                                                                                0)
                                                                                                                                                                                                             lexerProg_env))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) -/
def lexerProg_env_0 : sem_env v :=
  write_cons (implode (lit "Replidt")) (1, TypeStamp (implode (lit "Replidt")) 169 67)
    (write_cons (implode (lit "Ffit")) (1, TypeStamp (implode (lit "Ffit")) 169 66)
      (write_cons (implode (lit "Longidt")) (2, TypeStamp (implode (lit "Longidt")) 169 65)
        (write_cons (implode (lit "Symbolt")) (1, TypeStamp (implode (lit "Symbolt")) 169 64)
          (write_cons (implode (lit "Alphat")) (1, TypeStamp (implode (lit "Alphat")) 169 63)
            (write_cons (implode (lit "Tyvart")) (1, TypeStamp (implode (lit "Tyvart")) 169 62)
              (write_cons (implode (lit "Chart")) (1, TypeStamp (implode (lit "Chart")) 169 61)
                (write_cons (implode (lit "Stringt")) (1, TypeStamp (implode (lit "Stringt")) 169 60)
                  (write_cons (implode (lit "Realt")) (1, TypeStamp (implode (lit "Realt")) 169 59)
                    (write_cons (implode (lit "Wordt")) (1, TypeStamp (implode (lit "Wordt")) 169 58)
                      (write_cons (implode (lit "Hexintt")) (1, TypeStamp (implode (lit "Hexintt")) 169 57)
                        (write_cons (implode (lit "Intt")) (1, TypeStamp (implode (lit "Intt")) 169 56)
                          (write_cons (implode (lit "Withtypet")) (0, TypeStamp (implode (lit "Withtypet")) 169 55)
                            (write_cons (implode (lit "Witht")) (0, TypeStamp (implode (lit "Witht")) 169 54)
                              (write_cons (implode (lit "Whilet")) (0, TypeStamp (implode (lit "Whilet")) 169 53)
                                (write_cons (implode (lit "Wheret")) (0, TypeStamp (implode (lit "Wheret")) 169 52)
                                  (write_cons (implode (lit "Valt")) (0, TypeStamp (implode (lit "Valt")) 169 51)
                                    (write_cons (implode (lit "Typet")) (0, TypeStamp (implode (lit "Typet")) 169 50)
                                      (write_cons (implode (lit "Thent")) (0, TypeStamp (implode (lit "Thent")) 169 49)
                                        (write_cons (implode (lit "Structuret"))
                                          (0, TypeStamp (implode (lit "Structuret")) 169 48)
                                          (write_cons (implode (lit "Structt"))
                                            (0, TypeStamp (implode (lit "Structt")) 169 47)
                                            (write_cons (implode (lit "Signaturet"))
                                              (0, TypeStamp (implode (lit "Signaturet")) 169 46)
                                              (write_cons (implode (lit "Sigt"))
                                                (0, TypeStamp (implode (lit "Sigt")) 169 45)
                                                (write_cons (implode (lit "Sharingt"))
                                                  (0, TypeStamp (implode (lit "Sharingt")) 169 44)
                                                  (write_cons (implode (lit "Rect"))
                                                    (0, TypeStamp (implode (lit "Rect")) 169 43)
                                                    (write_cons (implode (lit "Raiset"))
                                                      (0, TypeStamp (implode (lit "Raiset")) 169 42)
                                                      (write_cons (implode (lit "Orelset"))
                                                        (0, TypeStamp (implode (lit "Orelset")) 169 41)
                                                        (write_cons (implode (lit "Opent"))
                                                          (0, TypeStamp (implode (lit "Opent")) 169 40)
                                                          (write_cons (implode (lit "Opt"))
                                                            (0, TypeStamp (implode (lit "Opt")) 169 39)
                                                            (write_cons (implode (lit "Oft"))
                                                              (0, TypeStamp (implode (lit "Oft")) 169 38)
                                                              (write_cons (implode (lit "Localt"))
                                                                (0, TypeStamp (implode (lit "Localt")) 169 37)
                                                                (write_cons (implode (lit "Lett"))
                                                                  (0, TypeStamp (implode (lit "Lett")) 169 36)
                                                                  (write_cons (implode (lit "Includet"))
                                                                    (0, TypeStamp (implode (lit "Includet")) 169 35)
                                                                    (write_cons (implode (lit "Int"))
                                                                      (0, TypeStamp (implode (lit "Int")) 169 34)
                                                                      (write_cons (implode (lit "Ift"))
                                                                        (0, TypeStamp (implode (lit "Ift")) 169 33)
                                                                        (write_cons (implode (lit "Handlet"))
                                                                          (0,
                                                                            TypeStamp (implode (lit "Handlet")) 169 32)
                                                                          (write_cons (implode (lit "Funt"))
                                                                            (0, TypeStamp (implode (lit "Funt")) 169 31)
                                                                            (write_cons (implode (lit "Fnt"))
                                                                              (0,
                                                                                TypeStamp (implode (lit "Fnt")) 169 30)
                                                                              (write_cons (implode (lit "Exceptiont"))
                                                                                (0,
                                                                                  TypeStamp (implode (lit "Exceptiont"))
                                                                                    169 29)
                                                                                (write_cons (implode (lit "Eqtypet"))
                                                                                  (0,
                                                                                    TypeStamp (implode (lit "Eqtypet"))
                                                                                      169 28)
                                                                                  (write_cons (implode (lit "Endt"))
                                                                                    (0,
                                                                                      TypeStamp (implode (lit "Endt"))
                                                                                        169 27)
                                                                                    (write_cons (implode (lit "Elset"))
                                                                                      (0,
                                                                                        TypeStamp
                                                                                          (implode (lit "Elset")) 169
                                                                                          26)
                                                                                      (write_cons
                                                                                        (implode (lit "Datatypet"))
                                                                                        (0,
                                                                                          TypeStamp
                                                                                            (implode (lit "Datatypet"))
                                                                                            169 25)
                                                                                        (write_cons
                                                                                          (implode (lit "Caset"))
                                                                                          (0,
                                                                                            TypeStamp
                                                                                              (implode (lit "Caset"))
                                                                                              169 24)
                                                                                          (write_cons
                                                                                            (implode (lit "Ast"))
                                                                                            (0,
                                                                                              TypeStamp
                                                                                                (implode (lit "Ast"))
                                                                                                169 23)
                                                                                            (write_cons
                                                                                              (implode (lit "Andalsot"))
                                                                                              (0,
                                                                                                TypeStamp
                                                                                                  (implode
                                                                                                    (lit "Andalsot"))
                                                                                                  169 22)
                                                                                              (write_cons
                                                                                                (implode (lit "Andt"))
                                                                                                (0,
                                                                                                  TypeStamp
                                                                                                    (implode
                                                                                                      (lit "Andt"))
                                                                                                    169 21)
                                                                                                (write_cons
                                                                                                  (implode
                                                                                                    (lit "Rbracet"))
                                                                                                  (0,
                                                                                                    TypeStamp
                                                                                                      (implode
                                                                                                        (lit "Rbracet"))
                                                                                                      169 20)
                                                                                                  (write_cons
                                                                                                    (implode
                                                                                                      (lit "Bart"))
                                                                                                    (0,
                                                                                                      TypeStamp
                                                                                                        (implode
                                                                                                          (lit "Bart"))
                                                                                                        169 19)
                                                                                                    (write_cons
                                                                                                      (implode
                                                                                                        (lit "Lbracet"))
                                                                                                      (0,
                                                                                                        TypeStamp
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Lbracet"))
                                                                                                          169 18)
                                                                                                      (write_cons
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Underbart"))
                                                                                                        (0,
                                                                                                          TypeStamp
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Underbart"))
                                                                                                            169 17)
                                                                                                        (write_cons
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Rbrackt"))
                                                                                                          (0,
                                                                                                            TypeStamp
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Rbrackt"))
                                                                                                              169 16)
                                                                                                          (write_cons
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Lbrackt"))
                                                                                                            (0,
                                                                                                              TypeStamp
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Lbrackt"))
                                                                                                                169 15)
                                                                                                            (write_cons
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Darrowt"))
                                                                                                              (0,
                                                                                                                TypeStamp
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Darrowt"))
                                                                                                                  169
                                                                                                                  14)
                                                                                                              (write_cons
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Equalst"))
                                                                                                                (0,
                                                                                                                  TypeStamp
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Equalst"))
                                                                                                                    169
                                                                                                                    13)
                                                                                                                (write_cons
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Semicolont"))
                                                                                                                  (0,
                                                                                                                    TypeStamp
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Semicolont"))
                                                                                                                      169
                                                                                                                      12)
                                                                                                                  (write_cons
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Sealt"))
                                                                                                                    (0,
                                                                                                                      TypeStamp
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Sealt"))
                                                                                                                        169
                                                                                                                        11)
                                                                                                                    (write_cons
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Colont"))
                                                                                                                      (0,
                                                                                                                        TypeStamp
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Colont"))
                                                                                                                          169
                                                                                                                          10)
                                                                                                                      (write_cons
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Dotst"))
                                                                                                                        (0,
                                                                                                                          TypeStamp
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Dotst"))
                                                                                                                            169
                                                                                                                            9)
                                                                                                                        (write_cons
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Arrowt"))
                                                                                                                          (0,
                                                                                                                            TypeStamp
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Arrowt"))
                                                                                                                              169
                                                                                                                              8)
                                                                                                                          (write_cons
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Commat"))
                                                                                                                            (0,
                                                                                                                              TypeStamp
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Commat"))
                                                                                                                                169
                                                                                                                                7)
                                                                                                                            (write_cons
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Start"))
                                                                                                                              (0,
                                                                                                                                TypeStamp
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Start"))
                                                                                                                                  169
                                                                                                                                  6)
                                                                                                                              (write_cons
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Rpart"))
                                                                                                                                (0,
                                                                                                                                  TypeStamp
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Rpart"))
                                                                                                                                    169
                                                                                                                                    5)
                                                                                                                                (write_cons
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Lpart"))
                                                                                                                                  (0,
                                                                                                                                    TypeStamp
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Lpart"))
                                                                                                                                      169
                                                                                                                                      4)
                                                                                                                                  (write_cons
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Hasht"))
                                                                                                                                    (0,
                                                                                                                                      TypeStamp
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Hasht"))
                                                                                                                                        169
                                                                                                                                        3)
                                                                                                                                    (write_cons
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "Lexerrort"))
                                                                                                                                      (0,
                                                                                                                                        TypeStamp
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Lexerrort"))
                                                                                                                                          169
                                                                                                                                          2)
                                                                                                                                      (write_cons
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Newlinet"))
                                                                                                                                        (0,
                                                                                                                                          TypeStamp
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Newlinet"))
                                                                                                                                            169
                                                                                                                                            1)
                                                                                                                                        (write_cons
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Whitespacet"))
                                                                                                                                          (1,
                                                                                                                                            TypeStamp
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Whitespacet"))
                                                                                                                                              169
                                                                                                                                              0)
                                                                                                                                          lexerProg_env)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/- HOL4: get_token_v =
  Closure (merge_env lexerProg_env_0 (merge_env from_cakeProg_env_206 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Lexerrort»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],
             If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #";")])
               (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #")")])
                  (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"'")])
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"#")]) (Con (SOME (Short «Hasht»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"'")])
                           (Con (SOME (Short «Tyvart»)) [App Implode [Var (Short «v5»)]])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"(")]) (Con (SOME (Short «Lpart»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #")")]) (Con (SOME (Short «Rpart»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]]))))
                  (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #",")])
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"*")]) (Con (SOME (Short «Start»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #",")])
                           (Con (SOME (Short «Commat»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #":")]) (Con (SOME (Short «Colont»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #";")])
                           (Con (SOME (Short «Semicolont»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))))
               (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"]")])
                  (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"Z")])
                     (If
                        (Log Andalso (App (Test (Compare Leq) CharT) [Lit (Char #"A"); Var (Short «v4»)])
                           (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"Z")]))
                        (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"=")])
                           (Con (SOME (Short «Equalst»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"[")]) (Con (SOME (Short «Lbrackt»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"]")])
                           (Con (SOME (Short «Rbrackt»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]]))))
                  (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"{")])
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"_")])
                        (Con (SOME (Short «Underbart»)) [])
                        (If
                           (Log Andalso (App (Test (Compare Leq) CharT) [Lit (Char #"a"); Var (Short «v4»)])
                              (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"z")]))
                           (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])
                           (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"{")])
                              (Con (SOME (Short «Lbracet»)) [])
                              (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]]))))
                     (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"|")]) (Con (SOME (Short «Bart»)) [])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"}")])
                           (Con (SOME (Short «Rbracet»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]]))))));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test (Compare Lt) CharT) [Var (Short «v4»); Lit (Char #"a")])
               (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #".")])
                  (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"'")])
                     (Con (SOME (Short «Tyvart»)) [App Implode [Var (Short «v5»)]])
                     (If
                        (App Equality
                           [Var (Short «v5»);
                            Con (SOME (Short «::»))
                              [Lit (Char #"-"); Con (SOME (Short «::»)) [Lit (Char #">"); Con (SOME (Short «[]»)) []]]])
                        (Con (SOME (Short «Arrowt»)) [])
                        (If
                           (App Equality
                              [Var (Short «v5»);
                               Con (SOME (Short «::»))
                                 [Lit (Char #".");
                                  Con (SOME (Short «::»))
                                    [Lit (Char #".");
                                     Con (SOME (Short «::»)) [Lit (Char #"."); Con (SOME (Short «[]»)) []]]]])
                           (Con (SOME (Short «Dotst»)) [])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]]))))
                  (If
                     (App Equality
                        [Var (Short «v5»);
                         Con (SOME (Short «::»))
                           [Lit (Char #":"); Con (SOME (Short «::»)) [Lit (Char #">"); Con (SOME (Short «[]»)) []]]])
                     (Con (SOME (Short «Sealt»)) [])
                     (If
                        (App Equality
                           [Var (Short «v5»);
                            Con (SOME (Short «::»))
                              [Lit (Char #"="); Con (SOME (Short «::»)) [Lit (Char #">"); Con (SOME (Short «[]»)) []]]])
                        (Con (SOME (Short «Darrowt»)) [])
                        (If
                           (Log Andalso (App (Test (Compare Leq) CharT) [Lit (Char #"A"); Var (Short «v4»)])
                              (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"Z")]))
                           (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])
                           (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))))
               (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"z")])
                  (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"i")])
                     (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"e")])
                        (If (App (Test (Compare Lt) CharT) [Var (Short «v4»); Lit (Char #"e")])
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"a");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"n");
                                        Con (SOME (Short «::»)) [Lit (Char #"d"); Con (SOME (Short «[]»)) []]]]])
                              (Con (SOME (Short «Andt»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"a");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"n");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"d");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"a");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"l");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"s");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"o"); Con (SOME (Short «[]»)) []]]]]]]]])
                                 (Con (SOME (Short «Andalsot»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"a");
                                           Con (SOME (Short «::»)) [Lit (Char #"s"); Con (SOME (Short «[]»)) []]]])
                                    (Con (SOME (Short «Ast»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"c");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"a");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"s");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]])
                                       (Con (SOME (Short «Caset»)) [])
                                       (If
                                          (App Equality
                                             [Var (Short «v5»);
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"d");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"a");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"t");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"a");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"t");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"y");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"p");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]])
                                          (Con (SOME (Short «Datatypet»)) [])
                                          (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))))
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"e");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"l");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"s");
                                           Con (SOME (Short «::»)) [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]])
                              (Con (SOME (Short «Elset»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"e");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"n");
                                           Con (SOME (Short «::»)) [Lit (Char #"d"); Con (SOME (Short «[]»)) []]]]])
                                 (Con (SOME (Short «Endt»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"e");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"q");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"t");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"y");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"p");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]])
                                    (Con (SOME (Short «Eqtypet»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"x");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"c");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"e");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"p");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"t");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"i");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"o");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]]]]]]]]])
                                       (Con (SOME (Short «Exceptiont»)) [])
                                       (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))))
                        (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"h")])
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"f");
                                     Con (SOME (Short «::»)) [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]])
                              (Con (SOME (Short «Fnt»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"f");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"u");
                                           Con (SOME (Short «::»)) [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]]])
                                 (Con (SOME (Short «Funt»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"h");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"a");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"n");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"d");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"l");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]])
                                    (Con (SOME (Short «Handlet»)) [])
                                    (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"i");
                                     Con (SOME (Short «::»)) [Lit (Char #"f"); Con (SOME (Short «[]»)) []]]])
                              (Con (SOME (Short «Ift»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"i");
                                        Con (SOME (Short «::»)) [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]])
                                 (Con (SOME (Short «Int»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"i");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"n");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"c");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"l");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"u");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"d");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]])
                                    (Con (SOME (Short «Includet»)) [])
                                    (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))))
                     (If (App (Test (Compare Leq) CharT) [Var (Short «v4»); Lit (Char #"r")])
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"l")])
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"l");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"e");
                                        Con (SOME (Short «::»)) [Lit (Char #"t"); Con (SOME (Short «[]»)) []]]]])
                              (Con (SOME (Short «Lett»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"l");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"o");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"c");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"a");
                                                 Con (SOME (Short «::»)) [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]])
                                 (Con (SOME (Short «Localt»)) [])
                                 (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])))
                           (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"o")])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"o");
                                        Con (SOME (Short «::»)) [Lit (Char #"f"); Con (SOME (Short «[]»)) []]]])
                                 (Con (SOME (Short «Oft»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"o");
                                           Con (SOME (Short «::»)) [Lit (Char #"p"); Con (SOME (Short «[]»)) []]]])
                                    (Con (SOME (Short «Opt»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"o");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"p");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"e");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]]]])
                                       (Con (SOME (Short «Opent»)) [])
                                       (If
                                          (App Equality
                                             [Var (Short «v5»);
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"o");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"r");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"e");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"l");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"s");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]])
                                          (Con (SOME (Short «Orelset»)) [])
                                          (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])))))
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"r");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"a");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"i");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"s");
                                                 Con (SOME (Short «::»)) [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]])
                                 (Con (SOME (Short «Raiset»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"r");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»)) [Lit (Char #"c"); Con (SOME (Short «[]»)) []]]]])
                                    (Con (SOME (Short «Rect»)) [])
                                    (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]])))))
                        (If (App (Test Equal CharT) [Var (Short «v4»); Lit (Char #"s")])
                           (If
                              (App Equality
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (Char #"s");
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"h");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"a");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"r");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"i");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"n");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"g"); Con (SOME (Short «[]»)) []]]]]]]]])
                              (Con (SOME (Short «Sharingt»)) [])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"s");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"i");
                                           Con (SOME (Short «::»)) [Lit (Char #"g"); Con (SOME (Short «[]»)) []]]]])
                                 (Con (SOME (Short «Sigt»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"s");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"i");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"g");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"n");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"a");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"t");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"u");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"r");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]])
                                    (Con (SOME (Short «Signaturet»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"s");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"t");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"r");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"u");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"c");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"t"); Con (SOME (Short «[]»)) []]]]]]]])
                                       (Con (SOME (Short «Structt»)) [])
                                       (If
                                          (App Equality
                                             [Var (Short «v5»);
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"s");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"t");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"r");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"u");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"c");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"t");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"u");
                                                                   Con (SOME (Short «::»))
                                                                     [Lit (Char #"r");
                                                                      Con (SOME (Short «::»))
                                                                        [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]]])
                                          (Con (SOME (Short «Structuret»)) [])
                                          (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))))
                           (If (App (Test (Compare Lt) CharT) [Var (Short «v4»); Lit (Char #"w")])
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"t");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"h");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»)) [Lit (Char #"n"); Con (SOME (Short «[]»)) []]]]]])
                                 (Con (SOME (Short «Thent»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"t");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"y");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"p");
                                                 Con (SOME (Short «::»)) [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]])
                                    (Con (SOME (Short «Typet»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"v");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"a");
                                                 Con (SOME (Short «::»)) [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]])
                                       (Con (SOME (Short «Valt»)) [])
                                       (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))
                              (If
                                 (App Equality
                                    [Var (Short «v5»);
                                     Con (SOME (Short «::»))
                                       [Lit (Char #"w");
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"h");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"e");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"r");
                                                 Con (SOME (Short «::»)) [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]])
                                 (Con (SOME (Short «Wheret»)) [])
                                 (If
                                    (App Equality
                                       [Var (Short «v5»);
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"w");
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"i");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"t");
                                                 Con (SOME (Short «::»)) [Lit (Char #"h"); Con (SOME (Short «[]»)) []]]]]])
                                    (Con (SOME (Short «Witht»)) [])
                                    (If
                                       (App Equality
                                          [Var (Short «v5»);
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"w");
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"i");
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"t");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"h");
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"t");
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"y");
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"p");
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"e"); Con (SOME (Short «[]»)) []]]]]]]]]])
                                       (Con (SOME (Short «Withtypet»)) [])
                                       (Con (SOME (Short «Alphat»)) [App Implode [Var (Short «v5»)]]))))))))
                  (Con (SOME (Short «Symbolt»)) [App Implode [Var (Short «v5»)]])))])]) -/
def get_token_v : v :=
  Closure (merge_env lexerProg_env_0 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "Lexerrort")))) []),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                If
                  (App (Test (Compare Leq) ast.CharT)
                    [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 59))])
                  (If
                    (App (Test (Compare Leq) ast.CharT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 41))])
                    (If
                      (App (Test (Compare Leq) ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 39))])
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 35))])
                        (Con (some («namespace».Short (implode (lit "Hasht")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 39))])
                          (Con (some («namespace».Short (implode (lit "Tyvart"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 40))])
                        (Con (some («namespace».Short (implode (lit "Lpart")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 41))])
                          (Con (some («namespace».Short (implode (lit "Rpart")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                    (If
                      (App (Test (Compare Leq) ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 44))])
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 42))])
                        (Con (some («namespace».Short (implode (lit "Start")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 44))])
                          (Con (some («namespace».Short (implode (lit "Commat")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 58))])
                        (Con (some («namespace».Short (implode (lit "Colont")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 59))])
                          (Con (some («namespace».Short (implode (lit "Semicolont")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))))
                  (If
                    (App (Test (Compare Leq) ast.CharT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 93))])
                    (If
                      (App (Test (Compare Leq) ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 90))])
                      (If
                        (Log Andalso
                          (App (Test (Compare Leq) ast.CharT)
                            [Lit (ast.Char (CHR 65)), Ident («namespace».Short (implode (lit "v4")))])
                          (App (Test (Compare Leq) ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 90))]))
                        (Con (some («namespace».Short (implode (lit "Alphat"))))
                          [App Implode [Ident («namespace».Short (implode (lit "v5")))]])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 61))])
                          (Con (some («namespace».Short (implode (lit "Equalst")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 91))])
                        (Con (some («namespace».Short (implode (lit "Lbrackt")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 93))])
                          (Con (some («namespace».Short (implode (lit "Rbrackt")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                    (If
                      (App (Test (Compare Leq) ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 123))])
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 95))])
                        (Con (some («namespace».Short (implode (lit "Underbart")))) [])
                        (If
                          (Log Andalso
                            (App (Test (Compare Leq) ast.CharT)
                              [Lit (ast.Char (CHR 97)), Ident («namespace».Short (implode (lit "v4")))])
                            (App (Test (Compare Leq) ast.CharT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 122))]))
                          (Con (some («namespace».Short (implode (lit "Alphat"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])
                          (If
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 123))])
                            (Con (some («namespace».Short (implode (lit "Lbracet")))) [])
                            (Con (some («namespace».Short (implode (lit "Symbolt"))))
                              [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                      (If
                        (App (Test ast.Equal ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 124))])
                        (Con (some («namespace».Short (implode (lit "Bart")))) [])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 125))])
                          (Con (some («namespace».Short (implode (lit "Rbracet")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Lt) ast.CharT)
                    [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 97))])
                  (If
                    (App (Test (Compare Leq) ast.CharT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 46))])
                    (If
                      (App (Test ast.Equal ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 39))])
                      (Con (some («namespace».Short (implode (lit "Tyvart"))))
                        [App Implode [Ident («namespace».Short (implode (lit "v5")))]])
                      (If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 45)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 62)), Con (some («namespace».Short (implode (lit "[]")))) []]]])
                        (Con (some («namespace».Short (implode (lit "Arrowt")))) [])
                        (If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 46)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 46)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 46)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "Dotst")))) [])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                    (If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (ast.Char (CHR 58)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 62)), Con (some («namespace».Short (implode (lit "[]")))) []]]])
                      (Con (some («namespace».Short (implode (lit "Sealt")))) [])
                      (If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 61)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 62)), Con (some («namespace».Short (implode (lit "[]")))) []]]])
                        (Con (some («namespace».Short (implode (lit "Darrowt")))) [])
                        (If
                          (Log Andalso
                            (App (Test (Compare Leq) ast.CharT)
                              [Lit (ast.Char (CHR 65)), Ident («namespace».Short (implode (lit "v4")))])
                            (App (Test (Compare Leq) ast.CharT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 90))]))
                          (Con (some («namespace».Short (implode (lit "Alphat"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])
                          (Con (some («namespace».Short (implode (lit "Symbolt"))))
                            [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))))
                  (If
                    (App (Test (Compare Leq) ast.CharT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 122))])
                    (If
                      (App (Test (Compare Leq) ast.CharT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 105))])
                      (If
                        (App (Test (Compare Leq) ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 101))])
                        (If
                          (App (Test (Compare Lt) ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 101))])
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 97)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 110)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 100)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "Andt")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 97)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 110)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 100)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 97)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 108)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 115)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 111)),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]]])
                              (Con (some («namespace».Short (implode (lit "Andalsot")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 97)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 115)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Con (some («namespace».Short (implode (lit "Ast")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 99)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 97)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 115)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                                  (Con (some («namespace».Short (implode (lit "Caset")))) [])
                                  (If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 100)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 97)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 116)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 97)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 116)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 121)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 112)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]])
                                    (Con (some («namespace».Short (implode (lit "Datatypet")))) [])
                                    (Con (some («namespace».Short (implode (lit "Alphat"))))
                                      [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))))
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 101)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 108)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 115)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 101)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                            (Con (some («namespace».Short (implode (lit "Elset")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 101)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 110)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 100)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "Endt")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 101)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 113)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 116)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 121)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 112)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 101)),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]])
                                (Con (some («namespace».Short (implode (lit "Eqtypet")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 101)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 120)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 99)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 112)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 116)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 105)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 111)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 110)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]])
                                  (Con (some («namespace».Short (implode (lit "Exceptiont")))) [])
                                  (Con (some («namespace».Short (implode (lit "Alphat"))))
                                    [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))))
                        (If
                          (App (Test (Compare Leq) ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 104))])
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 102)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 110)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (Con (some («namespace».Short (implode (lit "Fnt")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 102)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 117)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 110)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "Funt")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 104)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 110)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 100)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 101)),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]])
                                (Con (some («namespace».Short (implode (lit "Handlet")))) [])
                                (Con (some («namespace».Short (implode (lit "Alphat"))))
                                  [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 105)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 102)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (Con (some («namespace».Short (implode (lit "Ift")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 105)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 110)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Con (some («namespace».Short (implode (lit "Int")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 105)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 110)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 99)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 108)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 117)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 100)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]])
                                (Con (some («namespace».Short (implode (lit "Includet")))) [])
                                (Con (some («namespace».Short (implode (lit "Alphat"))))
                                  [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))))
                      (If
                        (App (Test (Compare Leq) ast.CharT)
                          [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 114))])
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 108))])
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 108)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 101)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 116)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                            (Con (some («namespace».Short (implode (lit "Lett")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 108)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 111)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 99)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 97)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 108)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "Localt")))) [])
                              (Con (some («namespace».Short (implode (lit "Alphat"))))
                                [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))
                          (If
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 111))])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 111)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 102)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Con (some («namespace».Short (implode (lit "Oft")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 111)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 112)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Con (some («namespace».Short (implode (lit "Opt")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 111)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 112)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 101)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 110)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                                  (Con (some («namespace».Short (implode (lit "Opent")))) [])
                                  (If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 111)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 114)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 101)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 108)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 115)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 101)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]])
                                    (Con (some («namespace».Short (implode (lit "Orelset")))) [])
                                    (Con (some («namespace».Short (implode (lit "Alphat"))))
                                      [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))))
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 114)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 97)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 105)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 115)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "Raiset")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 114)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 101)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 99)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "Rect")))) [])
                                (Con (some («namespace».Short (implode (lit "Alphat"))))
                                  [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))))
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 115))])
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 115)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 104)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 97)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 114)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 105)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 110)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 103)),
                                                            Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]]]]]]])
                            (Con (some («namespace».Short (implode (lit "Sharingt")))) [])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 115)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 105)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 103)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "Sigt")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 115)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 105)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 103)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 110)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 97)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 116)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 117)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 114)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 101)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]]]]]]]]])
                                (Con (some («namespace».Short (implode (lit "Signaturet")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 115)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 116)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 114)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 117)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 99)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 116)),
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]])
                                  (Con (some («namespace».Short (implode (lit "Structt")))) [])
                                  (If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 115)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 116)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 114)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 117)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 99)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 116)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 117)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 114)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 101)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]]]]]]]])
                                    (Con (some («namespace».Short (implode (lit "Structuret")))) [])
                                    (Con (some («namespace».Short (implode (lit "Alphat"))))
                                      [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))))
                          (If
                            (App (Test (Compare Lt) ast.CharT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (ast.Char (CHR 119))])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 116)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 104)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 101)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 110)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                              (Con (some («namespace».Short (implode (lit "Thent")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 116)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 121)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 112)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 101)),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                                (Con (some («namespace».Short (implode (lit "Typet")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 118)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 97)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 108)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                  (Con (some («namespace».Short (implode (lit "Valt")))) [])
                                  (Con (some («namespace».Short (implode (lit "Alphat"))))
                                    [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 119)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 104)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 101)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 114)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 101)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "Wheret")))) [])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 119)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 105)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 116)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 104)),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                                (Con (some («namespace».Short (implode (lit "Witht")))) [])
                                (If
                                  (App Equality
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 119)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 105)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 116)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 104)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 116)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (ast.Char (CHR 121)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (ast.Char (CHR 112)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (ast.Char (CHR 101)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]]])
                                  (Con (some («namespace».Short (implode (lit "Withtypet")))) [])
                                  (Con (some («namespace».Short (implode (lit "Alphat"))))
                                    [App Implode [Ident («namespace».Short (implode (lit "v5")))]]))))))))
                    (Con (some («namespace».Short (implode (lit "Symbolt"))))
                      [App Implode [Ident («namespace».Short (implode (lit "v5")))]])))])])

/- HOL4: lexerProg_env_1 = write «get_token» get_token_v lexerProg_env_0 -/
def lexerProg_env_1 : sem_env v := write (implode (lit "get_token")) get_token_v lexerProg_env_0

/- HOL4: read_char_as_3digits_v =
  Closure (merge_env lexerProg_env_1 (merge_env from_cakeProg_env_206 init_env)) «v7»
    (Let (SOME «v6») (App Opapp [App Opapp [Var (Short «list_take»); Lit (IntLit 3)]; Var (Short «v7»)])
       (Let (SOME «v5») (App Opapp [App Opapp [Var (Short «list_drop»); Lit (IntLit 3)]; Var (Short «v7»)])
          (If
             (App (Test (Compare Lt) IntT)
                [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 3)])
             (Con (SOME (Short «None»)) [])
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «foldl_1»);
                          Fun «v3»
                            (Fun «v2»
                               (Mat (Var (Short «v3»))
                                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                    If (App Opapp [Var (Long «Char» (Short «isDigit»)); Var (Short «v2»)])
                                      (Con (SOME (Short «Some»))
                                         [App (Arith Add IntT)
                                            [App (Arith Mul IntT) [Lit (IntLit 10); Var (Short «v1»)];
                                             Let (SOME «k»)
                                               (App (Arith Sub IntT)
                                                  [App (FromTo CharT IntT) [Var (Short «v2»)]; Lit (IntLit 48)])
                                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                  (Lit (IntLit 0)) (Var (Short «k»)))]]) (Con (SOME (Short «None»)) []))]))];
                       Con (SOME (Short «Some»)) [Lit (IntLit 0)]]; Var (Short «v6»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                  If (App (Test (Compare Lt) IntT) [Var (Short «v4»); Lit (IntLit 256)])
                    (Con (SOME (Short «Some»)) [Con NONE [App (FromTo IntT CharT) [Var (Short «v4»)]; Var (Short «v5»)]])
                    (Con (SOME (Short «None»)) []))])))) -/
def read_char_as_3digits_v : v :=
  Closure (merge_env lexerProg_env_1 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v7"))
    (Let (some (implode (lit "v6")))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "list_take"))), Lit (IntLit (int_of_num 3))],
          Ident («namespace».Short (implode (lit "v7")))])
      (Let (some (implode (lit "v5")))
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "list_drop"))), Lit (IntLit (int_of_num 3))],
            Ident («namespace».Short (implode (lit "v7")))])
        (If
          (App (Test (Compare Lt) ast.IntT)
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                  Ident («namespace».Short (implode (lit "v6")))],
              Lit (IntLit (int_of_num 3))])
          (Con (some («namespace».Short (implode (lit "None")))) [])
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "foldl_1"))),
                        Fun (implode (lit "v3"))
                          (Fun (implode (lit "v2"))
                            (Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "None")))) []),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                  If
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Char"))
                                            («namespace».Short (implode (lit "isDigit")))),
                                        Ident («namespace».Short (implode (lit "v2")))])
                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                      [App (Arith ast.Add ast.IntT)
                                          [App (Arith ast.Mul ast.IntT)
                                              [Lit (IntLit (int_of_num 10)),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub ast.IntT)
                                                [App (FromTo ast.CharT ast.IntT)
                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (IntLit (int_of_num 48))])
                                              (If
                                                (App (Test (Compare Lt) ast.IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))]])
                                    (Con (some («namespace».Short (implode (lit "None")))) []))]))],
                    Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))]],
                Ident («namespace».Short (implode (lit "v6")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                If
                  (App (Test (Compare Lt) ast.IntT)
                    [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 256))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [App (FromTo ast.IntT ast.CharT) [Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v5")))]])
                  (Con (some («namespace».Short (implode (lit "None")))) []))]))))

/- HOL4: lexerProg_env_2 = write «read_char_as_3digits» read_char_as_3digits_v lexerProg_env_1 -/
def lexerProg_env_2 : sem_env v :=
  write (implode (lit "read_char_as_3digits")) read_char_as_3digits_v lexerProg_env_1

/- HOL4: lexerProg_env_3 =
  write_cons «Errors» (0,TypeStamp «Errors» 170 7)
    (write_cons «Others» (1,TypeStamp «Others» 170 6)
       (write_cons «Ffis» (1,TypeStamp «Ffis» 170 5)
          (write_cons «Longs» (2,TypeStamp «Longs» 170 4)
             (write_cons «Words» (1,TypeStamp «Words» 170 3)
                (write_cons «Numbers» (1,TypeStamp «Numbers» 170 2)
                   (write_cons «Chars» (1,TypeStamp «Chars» 170 1)
                      (write_cons «Strings» (1,TypeStamp «Strings» 170 0) lexerProg_env_2))))))) -/
def lexerProg_env_3 : sem_env v :=
  write_cons (implode (lit "Errors")) (0, TypeStamp (implode (lit "Errors")) 170 7)
    (write_cons (implode (lit "Others")) (1, TypeStamp (implode (lit "Others")) 170 6)
      (write_cons (implode (lit "Ffis")) (1, TypeStamp (implode (lit "Ffis")) 170 5)
        (write_cons (implode (lit "Longs")) (2, TypeStamp (implode (lit "Longs")) 170 4)
          (write_cons (implode (lit "Words")) (1, TypeStamp (implode (lit "Words")) 170 3)
            (write_cons (implode (lit "Numbers")) (1, TypeStamp (implode (lit "Numbers")) 170 2)
              (write_cons (implode (lit "Chars")) (1, TypeStamp (implode (lit "Chars")) 170 1)
                (write_cons (implode (lit "Strings")) (1, TypeStamp (implode (lit "Strings")) 170 0)
                  lexerProg_env_2)))))))

/- HOL4: is_single_char_symbol_v =
  Closure (merge_env lexerProg_env_3 (merge_env from_cakeProg_env_206 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)];
        Con (SOME (Short «::»))
          [Lit (Char #"(");
           Con (SOME (Short «::»))
             [Lit (Char #")");
              Con (SOME (Short «::»))
                [Lit (Char #"[");
                 Con (SOME (Short «::»))
                   [Lit (Char #"]");
                    Con (SOME (Short «::»))
                      [Lit (Char #"{");
                       Con (SOME (Short «::»))
                         [Lit (Char #"}");
                          Con (SOME (Short «::»))
                            [Lit (Char #","); Con (SOME (Short «::»)) [Lit (Char #";"); Con (SOME (Short «[]»)) []]]]]]]]]]) -/
def is_single_char_symbol_v : v :=
  Closure (merge_env lexerProg_env_3 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
            Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (ast.Char (CHR 40)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (ast.Char (CHR 41)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 91)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 93)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 123)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 125)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 44)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 59)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]])

/- HOL4: lexerProg_env_4 = write «is_single_char_symbol» is_single_char_symbol_v lexerProg_env_3 -/
def lexerProg_env_4 : sem_env v :=
  write (implode (lit "is_single_char_symbol")) is_single_char_symbol_v lexerProg_env_3

/- HOL4: next_loc_v =
  Closure (merge_env lexerProg_env_4 (merge_env from_cakeProg_env_206 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Unknownpt»)) [],Con (SOME (Short «Unknownpt»)) []);
           (Pcon (SOME (Short «Eofpt»)) [],Con (SOME (Short «Eofpt»)) []);
           (Pcon (SOME (Short «Posn»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Posn»)) [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Var (Short «v3»)]])])) -/
def next_loc_v : v :=
  Closure (merge_env lexerProg_env_4 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
            Con (some («namespace».Short (implode (lit "Unknownpt")))) []),
          (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
            Con (some («namespace».Short (implode (lit "Eofpt")))) []),
          (Pcon (some («namespace».Short (implode (lit "Posn"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Posn"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App (Arith ast.Add ast.IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3")))]])]))

/- HOL4: lexerProg_env_5 = write «next_loc» next_loc_v lexerProg_env_4 -/
def lexerProg_env_5 : sem_env v := write (implode (lit "next_loc")) next_loc_v lexerProg_env_4

/- HOL4: issymbol_v =
  Closure (merge_env lexerProg_env_5 (merge_env from_cakeProg_env_206 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)];
        Con (SOME (Short «::»))
          [Lit (Char #"`");
           Con (SOME (Short «::»))
             [Lit (Char #"!");
              Con (SOME (Short «::»))
                [Lit (Char #"%");
                 Con (SOME (Short «::»))
                   [Lit (Char #"&");
                    Con (SOME (Short «::»))
                      [Lit (Char #"$");
                       Con (SOME (Short «::»))
                         [Lit (Char #"#");
                          Con (SOME (Short «::»))
                            [Lit (Char #"+");
                             Con (SOME (Short «::»))
                               [Lit (Char #"-");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"/");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #":");
                                      Con (SOME (Short «::»))
                                        [Lit (Char #"<");
                                         Con (SOME (Short «::»))
                                           [Lit (Char #"=");
                                            Con (SOME (Short «::»))
                                              [Lit (Char #">");
                                               Con (SOME (Short «::»))
                                                 [Lit (Char #"?");
                                                  Con (SOME (Short «::»))
                                                    [Lit (Char #"@");
                                                     Con (SOME (Short «::»))
                                                       [Lit (Char #"\\");
                                                        Con (SOME (Short «::»))
                                                          [Lit (Char #"~");
                                                           Con (SOME (Short «::»))
                                                             [Lit (Char #"^");
                                                              Con (SOME (Short «::»))
                                                                [Lit (Char #"|");
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Char #"*"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]) -/
def issymbol_v : v :=
  Closure (merge_env lexerProg_env_5 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
            Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (ast.Char (CHR 96)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (ast.Char (CHR 33)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 37)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 38)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 36)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 35)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 43)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 45)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 47)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 58)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 60)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 61)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 62)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 63)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 64)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 92)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (ast.Char (CHR 126)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (ast.Char (CHR 94)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Lit (ast.Char (CHR 124)),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 42)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]]]])

/- HOL4: lexerProg_env_6 = write «issymbol» issymbol_v lexerProg_env_5 -/
def lexerProg_env_6 : sem_env v := write (implode (lit "issymbol")) issymbol_v lexerProg_env_5

/- HOL4: implode_1_v =
  Recclosure (merge_env lexerProg_env_6 (merge_env from_cakeProg_env_206 init_env))
    [(«implode_1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v2»); App Opapp [Var (Short «implode_1»); Var (Short «v1»)]])])]
    «implode_1» -/
def implode_1_v : v :=
  Recclosure (merge_env lexerProg_env_6 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "implode_1"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "implode_1"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "implode_1"))

/- HOL4: lexerProg_env_7 = write «implode_1» implode_1_v lexerProg_env_6 -/
def lexerProg_env_7 : sem_env v := write (implode (lit "implode_1")) implode_1_v lexerProg_env_6

/- HOL4: read_while_v =
  Recclosure (merge_env lexerProg_env_7 (merge_env from_cakeProg_env_206 init_env))
    [(«read_while»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE
                  [App Opapp [Var (Short «implode_1»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]];
                   Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «read_while»); Var (Short «v3»)]; Var (Short «v1»)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]])
                  (Con NONE
                     [App Opapp [Var (Short «implode_1»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]))])))] «read_while» -/
def read_while_v : v :=
  Recclosure (merge_env lexerProg_env_7 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "read_while"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "implode_1"))),
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Ident («namespace».Short (implode (lit "v5")))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "read_while"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v5")))]])
                    (Con none
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "implode_1"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                Ident («namespace».Short (implode (lit "v5")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]))])))]
    (implode (lit "read_while"))

/- HOL4: lexerProg_env_8 = write «read_while» read_while_v lexerProg_env_7 -/
def lexerProg_env_8 : sem_env v := write (implode (lit "read_while")) read_while_v lexerProg_env_7

/- HOL4: read_ident_ret_v =
  Closure (merge_env lexerProg_env_8 (merge_env from_cakeProg_env_206 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)])
                (Con NONE
                   [Con (SOME (Short «Others»)) [Var (Short «v2»)]; Con NONE [Var (Short «v3»); Var (Short «v4»)]])
                (Con NONE
                   [Con (SOME (Short «Longs»))
                      [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]; Var (Short «v2»)];
                    Con NONE [Var (Short «v3»); Var (Short «v4»)]]))))) -/
def read_ident_ret_v : v :=
  Closure (merge_env lexerProg_env_8 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (If
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                Ident («namespace».Short (implode (lit "v1")))])
            (Con none
              [Con (some («namespace».Short (implode (lit "Others")))) [Ident («namespace».Short (implode (lit "v2")))],
                Con none
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v4")))]])
            (Con none
              [Con (some («namespace».Short (implode (lit "Longs"))))
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Con none
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v4")))]])))))

/- HOL4: lexerProg_env_9 = write «read_ident_ret» read_ident_ret_v lexerProg_env_8 -/
def lexerProg_env_9 : sem_env v := write (implode (lit "read_ident_ret")) read_ident_ret_v lexerProg_env_8

/- HOL4: isalphanumprime_v =
  Closure (merge_env lexerProg_env_9 (merge_env from_cakeProg_env_206 init_env)) «v1»
    (Log Orelse (App Opapp [Var (Long «Char» (Short «isAlphaNum»)); Var (Short «v1»)])
       (Log Orelse (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"'")])
          (App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"_")]))) -/
def isalphanumprime_v : v :=
  Closure (merge_env lexerProg_env_9 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v1"))
    (Log Orelse
      (App Opapp
        [Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isAlphaNum")))),
          Ident («namespace».Short (implode (lit "v1")))])
      (Log Orelse
        (App (Test ast.Equal ast.CharT) [Ident («namespace».Short (implode (lit "v1"))), Lit (ast.Char (CHR 39))])
        (App (Test ast.Equal ast.CharT) [Ident («namespace».Short (implode (lit "v1"))), Lit (ast.Char (CHR 95))])))

/- HOL4: lexerProg_env_10 = write «isalphanumprime» isalphanumprime_v lexerProg_env_9 -/
def lexerProg_env_10 : sem_env v := write (implode (lit "isalphanumprime")) isalphanumprime_v lexerProg_env_9

/- HOL4: read_ident_v =
  Recclosure (merge_env lexerProg_env_10 (merge_env from_cakeProg_env_206 init_env))
    [(«read_ident»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Mat (Var (Short «v13»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v14»); Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                If (App Opapp [Var (Short «is_single_char_symbol»); Var (Short «v12»)])
                  (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v15»)])
                     (Con NONE
                        [Con (SOME (Short «Others»))
                           [Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]];
                         Con NONE
                           [App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v14»)];
                            Var (Short «v11»)]])
                     (Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v14»); Var (Short «v11»)]]))
                  (If (App Opapp [Var (Short «issymbol»); Var (Short «v12»)])
                     (Let (SOME «v4»)
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «read_while»); Var (Short «issymbol»)]; Var (Short «v11»)];
                            Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                        (Mat (Var (Short «v4»))
                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                             Let (SOME «v1»)
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «next_loc»);
                                      App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]];
                                   Var (Short «v14»)])
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «read_ident_ret»); Var (Short «v15»)]; Var (Short «v3»)];
                                      Var (Short «v1»)]; Var (Short «v2»)]))]))
                     (If (App Opapp [Var (Long «Char» (Short «isAlpha»)); Var (Short «v12»)])
                        (Let (SOME «v10»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «read_while»); Var (Short «isalphanumprime»)];
                                  Var (Short «v11»)];
                               Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v10»))
                              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                Let (SOME «v7»)
                                  (App Opapp
                                     [App Opapp
                                        [Var (Short «next_loc»);
                                         App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)]];
                                      Var (Short «v14»)])
                                  (Mat (Var (Short «v8»))
                                     [(Pcon (SOME (Short «[]»)) [],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «read_ident_ret»); Var (Short «v15»)];
                                                Var (Short «v9»)]; Var (Short «v7»)]; Var (Short «v8»)]);
                                      (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                                       If (App (Test Equal CharT) [Var (Short «v6»); Lit (Char #".")])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «read_ident»); Var (Short «v5»)];
                                                Var (Short «v7»)];
                                             Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v15»)]])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «read_ident_ret»); Var (Short «v15»)];
                                                   Var (Short «v9»)]; Var (Short «v7»)]; Var (Short «v8»)]))]))]))
                        (Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v14»); Var (Short «v11»)]]))))])))]
    «read_ident» -/
def read_ident_v : v :=
  Recclosure (merge_env lexerProg_env_10 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "read_ident"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Errors")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "is_single_char_symbol"))),
                        Ident («namespace».Short (implode (lit "v12")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                          Ident («namespace».Short (implode (lit "v15")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Others"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 1))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Errors")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v11")))]]))
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "issymbol"))),
                          Ident («namespace».Short (implode (lit "v12")))])
                      (Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "read_while"))),
                                    Ident («namespace».Short (implode (lit "issymbol")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v12"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              Let (some (implode (lit "v1")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "next_loc"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v3")))]],
                                    Ident («namespace».Short (implode (lit "v14")))])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "read_ident_ret"))),
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Ident («namespace».Short (implode (lit "v2")))]))]))
                      (If
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isAlpha")))),
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Let (some (implode (lit "v10")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "read_while"))),
                                      Ident («namespace».Short (implode (lit "isalphanumprime")))],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Let (some (implode (lit "v7")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v9")))]],
                                      Ident («namespace».Short (implode (lit "v14")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "read_ident_ret"))),
                                                        Ident («namespace».Short (implode (lit "v15")))],
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v8")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                        If
                                          (App (Test ast.Equal ast.CharT)
                                            [Ident («namespace».Short (implode (lit "v6"))), Lit (ast.Char (CHR 46))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "read_ident"))),
                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v9"))),
                                                  Ident («namespace».Short (implode (lit "v15")))]])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "read_ident_ret"))),
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      Ident («namespace».Short (implode (lit "v9")))],
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Ident («namespace».Short (implode (lit "v8")))]))]))]))
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Errors")))) [],
                            Con none
                              [Ident («namespace».Short (implode (lit "v14"))),
                                Ident («namespace».Short (implode (lit "v11")))]]))))])))]
    (implode (lit "read_ident"))

/- HOL4: lexerProg_env_11 = write «read_ident» read_ident_v lexerProg_env_10 -/
def lexerProg_env_11 : sem_env v := write (implode (lit "read_ident")) read_ident_v lexerProg_env_10

/- HOL4: next_line_v =
  Closure (merge_env lexerProg_env_11 (merge_env from_cakeProg_env_206 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Unknownpt»)) [],Con (SOME (Short «Unknownpt»)) []);
        (Pcon (SOME (Short «Eofpt»)) [],Con (SOME (Short «Eofpt»)) []);
        (Pcon (SOME (Short «Posn»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Posn»)) [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]; Lit (IntLit 0)])]) -/
def next_line_v : v :=
  Closure (merge_env lexerProg_env_11 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
          Con (some («namespace».Short (implode (lit "Unknownpt")))) []),
        (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
          Con (some («namespace».Short (implode (lit "Eofpt")))) []),
        (Pcon (some («namespace».Short (implode (lit "Posn")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Posn"))))
            [App (Arith ast.Add ast.IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))],
              Lit (IntLit (int_of_num 0))])])

/- HOL4: lexerProg_env_12 = write «next_line» next_line_v lexerProg_env_11 -/
def lexerProg_env_12 : sem_env v := write (implode (lit "next_line")) next_line_v lexerProg_env_11

/- HOL4: read_string_v =
  Recclosure (merge_env lexerProg_env_12 (merge_env from_cakeProg_env_206 init_env))
    [(«read_string»,«v8»,
      Fun «v7»
        (Fun «v6»
           (If (App Equality [Var (Short «v8»); Con (SOME (Short «[]»)) []])
              (Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v6»); Con (SOME (Short «[]»)) []]])
              (If
                 (App (Test Equal CharT)
                    [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v8»)]; Lit (Char #"\"")])
                 (Con NONE
                    [Con (SOME (Short «Strings»)) [Var (Short «v7»)];
                     Con NONE [Var (Short «v6»); App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v8»)]]])
                 (If
                    (App (Test Equal CharT)
                       [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v8»)]; Lit (Char #"\n")])
                    (Con NONE
                       [Con (SOME (Short «Errors»)) [];
                        Con NONE
                          [App Opapp [Var (Short «next_line»); Var (Short «v6»)];
                           App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v8»)]]])
                    (If
                       (App (Arith Not BoolT)
                          [App (Test Equal CharT)
                             [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v8»)]; Lit (Char #"\\")]])
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [Var (Short «read_string»);
                                 App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v8»)]];
                              App ListAppend
                                [Var (Short «v7»);
                                 Con (SOME (Short «::»))
                                   [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v8»)];
                                    Con (SOME (Short «[]»)) []]]];
                           App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v6»)]])
                       (Mat (App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v8»)])
                          [(Pcon (SOME (Short «[]»)) [],
                            Con NONE
                              [Con (SOME (Short «Errors»)) [];
                               Con NONE [Var (Short «v6»); App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v8»)]]]);
                           (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                            If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"\\")])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                     App ListAppend
                                       [Var (Short «v7»);
                                        Con (SOME (Short «::»)) [Lit (Char #"\\"); Con (SOME (Short «[]»)) []]]];
                                  App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v6»)]])
                              (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"\"")])
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                        App ListAppend
                                          [Var (Short «v7»);
                                           Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]]];
                                     App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v6»)]])
                                 (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"a")])
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                           App ListAppend
                                             [Var (Short «v7»);
                                              Con (SOME (Short «::»)) [Lit (Char #"\a"); Con (SOME (Short «[]»)) []]]];
                                        App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v6»)]])
                                    (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"b")])
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                              App ListAppend
                                                [Var (Short «v7»);
                                                 Con (SOME (Short «::»)) [Lit (Char #"\b"); Con (SOME (Short «[]»)) []]]];
                                           App Opapp
                                             [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v6»)]])
                                       (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"t")])
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                                 App ListAppend
                                                   [Var (Short «v7»);
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"\t"); Con (SOME (Short «[]»)) []]]];
                                              App Opapp
                                                [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v6»)]])
                                          (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"n")])
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                                    App ListAppend
                                                      [Var (Short «v7»);
                                                       Con (SOME (Short «::»))
                                                         [Lit (Char #"\n"); Con (SOME (Short «[]»)) []]]];
                                                 App Opapp
                                                   [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                    Var (Short «v6»)]])
                                             (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"v")])
                                                (App Opapp
                                                   [App Opapp
                                                      [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                                       App ListAppend
                                                         [Var (Short «v7»);
                                                          Con (SOME (Short «::»))
                                                            [Lit (Char #"\v"); Con (SOME (Short «[]»)) []]]];
                                                    App Opapp
                                                      [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                       Var (Short «v6»)]])
                                                (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"f")])
                                                   (App Opapp
                                                      [App Opapp
                                                         [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                                          App ListAppend
                                                            [Var (Short «v7»);
                                                             Con (SOME (Short «::»))
                                                               [Lit (Char #"\f"); Con (SOME (Short «[]»)) []]]];
                                                       App Opapp
                                                         [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                          Var (Short «v6»)]])
                                                   (If (App (Test Equal CharT) [Var (Short «v5»); Lit (Char #"r")])
                                                      (App Opapp
                                                         [App Opapp
                                                            [App Opapp [Var (Short «read_string»); Var (Short «v4»)];
                                                             App ListAppend
                                                               [Var (Short «v7»);
                                                                Con (SOME (Short «::»))
                                                                  [Lit (Char #"\r"); Con (SOME (Short «[]»)) []]]];
                                                          App Opapp
                                                            [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                             Var (Short «v6»)]])
                                                      (If
                                                         (App Opapp
                                                            [Var (Long «Char» (Short «isDigit»)); Var (Short «v5»)])
                                                         (Mat
                                                            (App Opapp
                                                               [Var (Short «read_char_as_3digits»);
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v5»); Var (Short «v4»)]])
                                                            [(Pcon (SOME (Short «None»)) [],
                                                              Con NONE
                                                                [Con (SOME (Short «Errors»)) [];
                                                                 Con NONE
                                                                   [Var (Short «v6»);
                                                                    Con (SOME (Short «::»))
                                                                      [Var (Short «v5»); Var (Short «v4»)]]]);
                                                             (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                                              Mat (Var (Short «v3»))
                                                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                                  App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «read_string»); Var (Short «v1»)];
                                                                        App ListAppend
                                                                          [Var (Short «v7»);
                                                                           Con (SOME (Short «::»))
                                                                             [Var (Short «v2»);
                                                                              Con (SOME (Short «[]»)) []]]];
                                                                     App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «next_loc»); Lit (IntLit 4)];
                                                                        Var (Short «v6»)]])])])
                                                         (Con NONE
                                                            [Con (SOME (Short «Errors»)) [];
                                                             Con NONE
                                                               [Var (Short «v6»);
                                                                App Opapp
                                                                  [Var (Long «List» (Short «tl»)); Var (Short «v8»)]]])))))))))))])))))))]
    «read_string» -/
def read_string_v : v :=
  Recclosure (merge_env lexerProg_env_12 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "read_string"), implode (lit "v8"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v6"))
            (If
              (App Equality
                [Ident («namespace».Short (implode (lit "v8"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []])
              (Con none
                [Con (some («namespace».Short (implode (lit "Errors")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              (If
                (App (Test ast.Equal ast.CharT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    Lit (ast.Char (CHR 34))])
                (Con none
                  [Con (some («namespace».Short (implode (lit "Strings"))))
                      [Ident («namespace».Short (implode (lit "v7")))],
                    Con none
                      [Ident («namespace».Short (implode (lit "v6"))),
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                            Ident («namespace».Short (implode (lit "v8")))]]])
                (If
                  (App (Test ast.Equal ast.CharT)
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Lit (ast.Char (CHR 10))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Errors")))) [],
                      Con none
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "next_line"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                              Ident («namespace».Short (implode (lit "v8")))]]])
                  (If
                    (App (Arith ast.Not BoolT)
                      [App (Test ast.Equal ast.CharT)
                          [App Opapp
                              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Lit (ast.Char (CHR 92))]])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "read_string"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "tl")))),
                                    Ident («namespace».Short (implode (lit "v8")))]],
                            App ListAppend
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v6")))]])
                    (Mat
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                          Ident («namespace».Short (implode (lit "v8")))])
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Errors")))) [],
                              Con none
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "tl")))),
                                      Ident («namespace».Short (implode (lit "v8")))]]]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                          If
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 92))])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "read_string"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App ListAppend
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 92)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "next_loc"))),
                                        Lit (IntLit (int_of_num 2))],
                                    Ident («namespace».Short (implode (lit "v6")))]])
                            (If
                              (App (Test ast.Equal ast.CharT)
                                [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 34))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "read_string"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      App ListAppend
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 34)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                          Lit (IntLit (int_of_num 2))],
                                      Ident («namespace».Short (implode (lit "v6")))]])
                              (If
                                (App (Test ast.Equal ast.CharT)
                                  [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 97))])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "read_string"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        App ListAppend
                                          [Ident («namespace».Short (implode (lit "v7"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 7)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "next_loc"))),
                                            Lit (IntLit (int_of_num 2))],
                                        Ident («namespace».Short (implode (lit "v6")))]])
                                (If
                                  (App (Test ast.Equal ast.CharT)
                                    [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 98))])
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "read_string"))),
                                              Ident («namespace».Short (implode (lit "v4")))],
                                          App ListAppend
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 8)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "next_loc"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v6")))]])
                                  (If
                                    (App (Test ast.Equal ast.CharT)
                                      [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 116))])
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "read_string"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            App ListAppend
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 9)),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "next_loc"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v6")))]])
                                    (If
                                      (App (Test ast.Equal ast.CharT)
                                        [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 110))])
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "read_string"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              App ListAppend
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 10)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "next_loc"))),
                                                  Lit (IntLit (int_of_num 2))],
                                              Ident («namespace».Short (implode (lit "v6")))]])
                                      (If
                                        (App (Test ast.Equal ast.CharT)
                                          [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 118))])
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "read_string"))),
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                App ListAppend
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (ast.Char (CHR 11)),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "next_loc"))),
                                                    Lit (IntLit (int_of_num 2))],
                                                Ident («namespace».Short (implode (lit "v6")))]])
                                        (If
                                          (App (Test ast.Equal ast.CharT)
                                            [Ident («namespace».Short (implode (lit "v5"))), Lit (ast.Char (CHR 102))])
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "read_string"))),
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (ast.Char (CHR 12)),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "next_loc"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  Ident («namespace».Short (implode (lit "v6")))]])
                                          (If
                                            (App (Test ast.Equal ast.CharT)
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Lit (ast.Char (CHR 114))])
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "read_string"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    App ListAppend
                                                      [Ident («namespace».Short (implode (lit "v7"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (ast.Char (CHR 13)),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "next_loc"))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    Ident («namespace».Short (implode (lit "v6")))]])
                                            (If
                                              (App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "Char"))
                                                      («namespace».Short (implode (lit "isDigit")))),
                                                  Ident («namespace».Short (implode (lit "v5")))])
                                              (Mat
                                                (App Opapp
                                                  [Ident («namespace».Short (implode (lit "read_char_as_3digits"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v5"))),
                                                        Ident («namespace».Short (implode (lit "v4")))]])
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                                Ident («namespace».Short (implode (lit "v4")))]]]),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v3"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                          App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "read_string"))),
                                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                                  App ListAppend
                                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short (implode (lit "next_loc"))),
                                                                      Lit (IntLit (int_of_num 4))],
                                                                  Ident («namespace».Short (implode (lit "v6")))]])])])
                                              (Con none
                                                [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "tl")))),
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v8")))]]])))))))))))])))))))]
    (implode (lit "read_string"))

/- HOL4: lexerProg_env_13 = write «read_string» read_string_v lexerProg_env_12 -/
def lexerProg_env_13 : sem_env v := write (implode (lit "read_string")) read_string_v lexerProg_env_12

/- HOL4: mkchars_v =
  Closure (merge_env lexerProg_env_13 (merge_env from_cakeProg_env_206 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «Strings»)) [Pvar «v1»],
         If (App (Test Equal IntT) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v1»)]; Lit (IntLit 1)])
           (Con (SOME (Short «Chars»)) [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)]])
           (Con (SOME (Short «Errors»)) [])); (Pcon (SOME (Short «Chars»)) [Pvar «v2»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Numbers»)) [Pvar «v3»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Words»)) [Pvar «v4»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Longs»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Ffis»)) [Pvar «v7»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Others»)) [Pvar «v8»],Con (SOME (Short «Errors»)) []);
        (Pcon (SOME (Short «Errors»)) [],Con (SOME (Short «Errors»)) [])]) -/
def mkchars_v : v :=
  Closure (merge_env lexerProg_env_13 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon (some («namespace».Short (implode (lit "Strings")))) [Pvar (implode (lit "v1"))],
          If
            (App (Test ast.Equal ast.IntT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Lit (IntLit (int_of_num 1))])
            (Con (some («namespace».Short (implode (lit "Chars"))))
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                    Ident («namespace».Short (implode (lit "v1")))]])
            (Con (some («namespace».Short (implode (lit "Errors")))) [])),
        (Pcon (some («namespace».Short (implode (lit "Chars")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Numbers")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Words")))) [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Longs")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ffis")))) [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Others")))) [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "Errors")))) []),
        (Pcon (some («namespace».Short (implode (lit "Errors")))) [],
          Con (some («namespace».Short (implode (lit "Errors")))) [])])

/- HOL4: lexerProg_env_14 = write «mkchars» mkchars_v lexerProg_env_13 -/
def lexerProg_env_14 : sem_env v := write (implode (lit "mkchars")) mkchars_v lexerProg_env_13

/- HOL4: read_fficall_v =
  Recclosure (merge_env lexerProg_env_14 (merge_env from_cakeProg_env_206 init_env))
    [(«read_fficall»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v5»); Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #")")])
                  (Con NONE
                     [Con (SOME (Short «Ffis»)) [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]];
                      Con NONE
                        [App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v5»)];
                         Var (Short «v1»)]])
                  (If (App (Test Equal CharT) [Var (Short «v2»); Lit (Char #"\n")])
                     (Con NONE [Con (SOME (Short «Errors»)) []; Con NONE [Var (Short «v5»); Var (Short «v1»)]])
                     (If (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «v2»)])
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «read_fficall»); Var (Short «v1»)]; Var (Short «v3»)];
                            App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v5»)]])
                        (App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «read_fficall»); Var (Short «v1»)];
                               Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]];
                            App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v5»)]]))))])))]
    «read_fficall» -/
def read_fficall_v : v :=
  Recclosure (merge_env lexerProg_env_14 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "read_fficall"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Errors")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal ast.CharT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (ast.Char (CHR 41))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Ffis"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 2))],
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v1")))]])
                    (If
                      (App (Test ast.Equal ast.CharT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (ast.Char (CHR 10))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Errors")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v1")))]])
                      (If
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isSpace")))),
                            Ident («namespace».Short (implode (lit "v2")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "read_fficall"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Ident («namespace».Short (implode (lit "v3")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v5")))]])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "read_fficall"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v3")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v5")))]]))))])))]
    (implode (lit "read_fficall"))

/- HOL4: lexerProg_env_15 = write «read_fficall» read_fficall_v lexerProg_env_14 -/
def lexerProg_env_15 : sem_env v := write (implode (lit "read_fficall")) read_fficall_v lexerProg_env_14

/- HOL4: skip_comment_v =
  Recclosure (merge_env lexerProg_env_15 (merge_env from_cakeProg_env_206 init_env))
    [(«skip_comment»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    If
                      (App Equality
                         [Con (SOME (Short «::»))
                            [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                          Con (SOME (Short «::»))
                            [Lit (Char #"("); Con (SOME (Short «::»)) [Lit (Char #"*"); Con (SOME (Short «[]»)) []]]])
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «skip_comment»); Var (Short «v1»)];
                             App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                          App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v7»)]])
                      (If
                         (App Equality
                            [Con (SOME (Short «::»))
                               [Var (Short «v4»);
                                Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                             Con (SOME (Short «::»))
                               [Lit (Char #"*"); Con (SOME (Short «::»)) [Lit (Char #")"); Con (SOME (Short «[]»)) []]]])
                         (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)])
                            (Con (SOME (Short «Some»))
                               [Con NONE
                                  [Var (Short «v1»);
                                   App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v7»)]]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «skip_comment»); Var (Short «v1»)];
                                   App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                                App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v7»)]]))
                         (If (App (Test Equal IntT) [App (FromTo CharT IntT) [Var (Short «v4»)]; Lit (IntLit 10)])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «skip_comment»);
                                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v6»)];
                                App Opapp [Var (Short «next_line»); Var (Short «v7»)]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «skip_comment»);
                                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]; Var (Short «v6»)];
                                App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v7»)]]))))])])))]
    «skip_comment» -/
def skip_comment_v : v :=
  Recclosure (merge_env lexerProg_env_15 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "skip_comment"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        If
                          (App Equality
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (ast.Char (CHR 40)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (ast.Char (CHR 42)), Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "skip_comment"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  App (Arith ast.Add ast.IntT)
                                    [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 2))],
                                  Ident («namespace».Short (implode (lit "v7")))]])
                          (If
                            (App Equality
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 42)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 41)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (If
                              (App (Test ast.Equal ast.IntT)
                                [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
                              (Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "next_loc"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v7")))]]])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "skip_comment"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      App (Arith ast.Sub ast.IntT)
                                        [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                          Lit (IntLit (int_of_num 2))],
                                      Ident («namespace».Short (implode (lit "v7")))]]))
                            (If
                              (App (Test ast.Equal ast.IntT)
                                [App (FromTo ast.CharT ast.IntT) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (IntLit (int_of_num 10))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "skip_comment"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "next_line"))),
                                      Ident («namespace».Short (implode (lit "v7")))]])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "skip_comment"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                          Lit (IntLit (int_of_num 1))],
                                      Ident («namespace».Short (implode (lit "v7")))]]))))])])))]
    (implode (lit "skip_comment"))

/- HOL4: lexerProg_env_16 = write «skip_comment» skip_comment_v lexerProg_env_15 -/
def lexerProg_env_16 : sem_env v := write (implode (lit "skip_comment")) skip_comment_v lexerProg_env_15

/- HOL4: next_sym_alt_v =
  Recclosure (merge_env lexerProg_env_16 (merge_env from_cakeProg_env_206 init_env))
    [(«next_sym_alt»,«v44»,
      Fun «v45»
        (Mat (Var (Short «v44»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v43»; Pvar «v42»],
             If (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"\n")])
               (App Opapp
                  [App Opapp [Var (Short «next_sym_alt»); Var (Short «v42»)];
                   App Opapp [Var (Short «next_line»); Var (Short «v45»)]])
               (If (App Opapp [Var (Long «Char» (Short «isSpace»)); Var (Short «v43»)])
                  (App Opapp
                     [App Opapp [Var (Short «next_sym_alt»); Var (Short «v42»)];
                      App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v45»)]])
                  (If (App Opapp [Var (Long «Char» (Short «isDigit»)); Var (Short «v43»)])
                     (If
                        (Log Andalso
                           (Log Andalso
                              (App (Arith Not BoolT) [App Equality [Var (Short «v42»); Con (SOME (Short «[]»)) []]])
                              (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"0")]))
                           (App (Test Equal CharT)
                              [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v42»)]; Lit (Char #"w")]))
                        (If
                           (App Equality
                              [App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)];
                               Con (SOME (Short «[]»)) []])
                           (Con (SOME (Short «Some»))
                              [Con NONE
                                 [Con (SOME (Short «Errors»)) [];
                                  Con NONE
                                    [Con (SOME (Short «Locs»)) [Var (Short «v45»); Var (Short «v45»)];
                                     Con (SOME (Short «[]»)) []]]])
                           (If
                              (App Opapp
                                 [Var (Long «Char» (Short «isDigit»));
                                  App Opapp
                                    [Var (Long «List» (Short «hd»));
                                     App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]]])
                              (Let (SOME «v3»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «read_while»); Var (Long «Char» (Short «isDigit»))];
                                        App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]];
                                     Con (SOME (Short «[]»)) []])
                                 (Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con (SOME (Short «Some»))
                                        [Con NONE
                                           [Con (SOME (Short «Words»))
                                              [App Opapp [Var (Short «num_from_dec_string_alt»); Var (Short «v2»)]];
                                            Con NONE
                                              [Con (SOME (Short «Locs»))
                                                 [Var (Short «v45»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Short «next_loc»);
                                                        App (Arith Add IntT)
                                                          [App Opapp
                                                             [Var (Long «List» (Short «length»)); Var (Short «v2»)];
                                                           Lit (IntLit 1)]]; Var (Short «v45»)]]; Var (Short «v1»)]]])]))
                              (If
                                 (App (Test Equal CharT)
                                    [App Opapp
                                       [Var (Long «List» (Short «hd»));
                                        App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]]; Lit (Char #"x")])
                                 (Let (SOME «v6»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «read_while»); Var (Short «ishexdigit»)];
                                           App Opapp
                                             [Var (Long «List» (Short «tl»));
                                              App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]]];
                                        Con (SOME (Short «[]»)) []])
                                    (Mat (Var (Short «v6»))
                                       [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                         Con (SOME (Short «Some»))
                                           [Con NONE
                                              [Con (SOME (Short «Words»))
                                                 [App Opapp [Var (Short «num_from_hex_string_alt»); Var (Short «v5»)]];
                                               Con NONE
                                                 [Con (SOME (Short «Locs»))
                                                    [Var (Short «v45»);
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «next_loc»);
                                                           App (Arith Add IntT)
                                                             [App Opapp
                                                                [Var (Long «List» (Short «length»)); Var (Short «v5»)];
                                                              Lit (IntLit 2)]]; Var (Short «v45»)]]; Var (Short «v4»)]]])]))
                                 (Con (SOME (Short «Some»))
                                    [Con NONE
                                       [Con (SOME (Short «Errors»)) [];
                                        Con NONE
                                          [Con (SOME (Short «Locs»)) [Var (Short «v45»); Var (Short «v45»)];
                                           App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]]]]))))
                        (If
                           (Log Andalso
                              (Log Andalso
                                 (App (Arith Not BoolT) [App Equality [Var (Short «v42»); Con (SOME (Short «[]»)) []]])
                                 (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"0")]))
                              (App (Test Equal CharT)
                                 [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v42»)]; Lit (Char #"x")]))
                           (Let (SOME «v9»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «read_while»); Var (Short «ishexdigit»)];
                                     App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]];
                                  Con (SOME (Short «[]»)) []])
                              (Mat (Var (Short «v9»))
                                 [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                   Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Con (SOME (Short «Numbers»))
                                           [App Opapp [Var (Short «num_from_hex_string_alt»); Var (Short «v8»)]];
                                         Con NONE
                                           [Con (SOME (Short «Locs»))
                                              [Var (Short «v45»);
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «next_loc»);
                                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]];
                                                  Var (Short «v45»)]]; Var (Short «v7»)]]])]))
                           (Let (SOME «v12»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «read_while»); Var (Long «Char» (Short «isDigit»))];
                                     Var (Short «v42»)]; Con (SOME (Short «[]»)) []])
                              (Mat (Var (Short «v12»))
                                 [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                   Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Con (SOME (Short «Numbers»))
                                           [App Opapp
                                              [Var (Short «num_from_dec_string_alt»);
                                               Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v11»)]]];
                                         Con NONE
                                           [Con (SOME (Short «Locs»))
                                              [Var (Short «v45»);
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «next_loc»);
                                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v11»)]];
                                                  Var (Short «v45»)]]; Var (Short «v10»)]]])]))))
                     (If
                        (Log Andalso
                           (Log Andalso (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"~")])
                              (App (Arith Not BoolT) [App Equality [Var (Short «v42»); Con (SOME (Short «[]»)) []]]))
                           (App Opapp
                              [Var (Long «Char» (Short «isDigit»));
                               App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v42»)]]))
                        (Let (SOME «v15»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «read_while»); Var (Long «Char» (Short «isDigit»))];
                                  Var (Short «v42»)]; Con (SOME (Short «[]»)) []])
                           (Mat (Var (Short «v15»))
                              [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Con (SOME (Short «Numbers»))
                                        [App (Arith Sub IntT)
                                           [Lit (IntLit 0);
                                            App Opapp [Var (Short «num_from_dec_string_alt»); Var (Short «v14»)]]];
                                      Con NONE
                                        [Con (SOME (Short «Locs»))
                                           [Var (Short «v45»);
                                            App Opapp
                                              [App Opapp
                                                 [Var (Short «next_loc»);
                                                  App (Arith Add IntT)
                                                    [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v14»)];
                                                     Lit (IntLit 1)]]; Var (Short «v45»)]]; Var (Short «v13»)]]])]))
                        (If (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"'")])
                           (Let (SOME «v18»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «read_while»); Var (Short «isalphanumprime»)];
                                     Var (Short «v42»)];
                                  Con (SOME (Short «::»)) [Var (Short «v43»); Con (SOME (Short «[]»)) []]])
                              (Mat (Var (Short «v18»))
                                 [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                   Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Con (SOME (Short «Others»)) [Var (Short «v17»)];
                                         Con NONE
                                           [Con (SOME (Short «Locs»))
                                              [Var (Short «v45»);
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «next_loc»);
                                                     Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App Opapp
                                                             [Var (Long «List» (Short «length»)); Var (Short «v17»)];
                                                           Lit (IntLit 1)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))]; Var (Short «v45»)]]; Var (Short «v16»)]]])]))
                           (If (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"\"")])
                              (Let (SOME «v23»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «read_string»); Var (Short «v42»)];
                                        Con (SOME (Short «[]»)) []];
                                     App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v45»)]])
                                 (Mat (Var (Short «v23»))
                                    [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                      Mat (Var (Short «v21»))
                                        [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                                          Con (SOME (Short «Some»))
                                            [Con NONE
                                               [Var (Short «v22»);
                                                Con NONE
                                                  [Con (SOME (Short «Locs»)) [Var (Short «v45»); Var (Short «v20»)];
                                                   Var (Short «v19»)]]])])]))
                              (If
                                 (App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «isPrefix»));
                                        Con (SOME (Short «::»))
                                          [Lit (Char #"*");
                                           Con (SOME (Short «::»)) [Lit (Char #")"); Con (SOME (Short «[]»)) []]]];
                                     Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]])
                                 (Con (SOME (Short «Some»))
                                    [Con NONE
                                       [Con (SOME (Short «Errors»)) [];
                                        Con NONE
                                          [Con (SOME (Short «Locs»))
                                             [Var (Short «v45»);
                                              App Opapp
                                                [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v45»)]];
                                           App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]]]])
                                 (If
                                    (App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «isPrefix»));
                                           Con (SOME (Short «::»))
                                             [Lit (Char #"#");
                                              Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]]];
                                        Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]])
                                    (Let (SOME «v28»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «read_string»);
                                                 App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]];
                                              Con (SOME (Short «[]»)) []];
                                           App Opapp
                                             [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v45»)]])
                                       (Mat (Var (Short «v28»))
                                          [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                            Mat (Var (Short «v26»))
                                              [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                                                Con (SOME (Short «Some»))
                                                  [Con NONE
                                                     [App Opapp [Var (Short «mkchars»); Var (Short «v27»)];
                                                      Con NONE
                                                        [Con (SOME (Short «Locs»))
                                                           [Var (Short «v45»); Var (Short «v25»)]; Var (Short «v24»)]]])])]))
                                    (If
                                       (App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «isPrefix»));
                                              Con (SOME (Short «::»))
                                                [Lit (Char #"#");
                                                 Con (SOME (Short «::»)) [Lit (Char #"("); Con (SOME (Short «[]»)) []]]];
                                           Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]])
                                       (Let (SOME «v33»)
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [Var (Short «read_fficall»);
                                                    App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]];
                                                 Con (SOME (Short «[]»)) []];
                                              App Opapp
                                                [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)]; Var (Short «v45»)]])
                                          (Mat (Var (Short «v33»))
                                             [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                                               Mat (Var (Short «v31»))
                                                 [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                                   Con (SOME (Short «Some»))
                                                     [Con NONE
                                                        [Var (Short «v32»);
                                                         Con NONE
                                                           [Con (SOME (Short «Locs»))
                                                              [Var (Short «v45»); Var (Short «v30»)]; Var (Short «v29»)]]])])]))
                                       (If
                                          (App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «isPrefix»));
                                                 Con (SOME (Short «::»))
                                                   [Lit (Char #"(");
                                                    Con (SOME (Short «::»))
                                                      [Lit (Char #"*"); Con (SOME (Short «[]»)) []]]];
                                              Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]])
                                          (Mat
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «skip_comment»);
                                                       App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v42»)]];
                                                    Lit (IntLit 0)];
                                                 App Opapp
                                                   [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                    Var (Short «v45»)]])
                                             [(Pcon (SOME (Short «None»)) [],
                                               Con (SOME (Short «Some»))
                                                 [Con NONE
                                                    [Con (SOME (Short «Errors»)) [];
                                                     Con NONE
                                                       [Con (SOME (Short «Locs»))
                                                          [Var (Short «v45»);
                                                           App Opapp
                                                             [App Opapp [Var (Short «next_loc»); Lit (IntLit 2)];
                                                              Var (Short «v45»)]]; Con (SOME (Short «[]»)) []]]]);
                                              (Pcon (SOME (Short «Some»)) [Pvar «v36»],
                                               Mat (Var (Short «v36»))
                                                 [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                                   App Opapp
                                                     [App Opapp [Var (Short «next_sym_alt»); Var (Short «v35»)];
                                                      Var (Short «v34»)])])])
                                          (If (App (Test Equal CharT) [Var (Short «v43»); Lit (Char #"_")])
                                             (Con (SOME (Short «Some»))
                                                [Con NONE
                                                   [Con (SOME (Short «Others»))
                                                      [Con (SOME (Short «::»))
                                                         [Lit (Char #"_"); Con (SOME (Short «[]»)) []]];
                                                    Con NONE
                                                      [Con (SOME (Short «Locs»)) [Var (Short «v45»); Var (Short «v45»)];
                                                       Var (Short «v42»)]]])
                                             (Let (SOME «v41»)
                                                (App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «read_ident»);
                                                          Con (SOME (Short «::»)) [Var (Short «v43»); Var (Short «v42»)]];
                                                       Var (Short «v45»)]; Con (SOME (Short «[]»)) []])
                                                (Mat (Var (Short «v41»))
                                                   [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                                     Mat (Var (Short «v39»))
                                                       [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                                         Con (SOME (Short «Some»))
                                                           [Con NONE
                                                              [Var (Short «v40»);
                                                               Con NONE
                                                                 [Con (SOME (Short «Locs»))
                                                                    [Var (Short «v45»); Var (Short «v38»)];
                                                                  Var (Short «v37»)]]])])])))))))))))))]))]
    «next_sym_alt» -/
def next_sym_alt_v : v :=
  Recclosure (merge_env lexerProg_env_16 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "next_sym_alt"), implode (lit "v44"),
        Fun (implode (lit "v45"))
          (Mat (Ident («namespace».Short (implode (lit "v44"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                If
                  (App (Test ast.Equal ast.CharT)
                    [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 10))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "next_sym_alt"))),
                          Ident («namespace».Short (implode (lit "v42")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "next_line"))),
                          Ident («namespace».Short (implode (lit "v45")))]])
                  (If
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isSpace")))),
                        Ident («namespace».Short (implode (lit "v43")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "next_sym_alt"))),
                            Ident («namespace».Short (implode (lit "v42")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "next_loc"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v45")))]])
                    (If
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isDigit")))),
                          Ident («namespace».Short (implode (lit "v43")))])
                      (If
                        (Log Andalso
                          (Log Andalso
                            (App (Arith ast.Not BoolT)
                              [App Equality
                                  [Ident («namespace».Short (implode (lit "v42"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 48))]))
                          (App (Test ast.Equal ast.CharT)
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  Ident («namespace».Short (implode (lit "v42")))],
                              Lit (ast.Char (CHR 119))]))
                        (If
                          (App Equality
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                                  Ident («namespace».Short (implode (lit "v42")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Locs"))))
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v45")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (If
                            (App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Char"))
                                    («namespace».Short (implode (lit "isDigit")))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "hd")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "tl")))),
                                        Ident («namespace».Short (implode (lit "v42")))]]])
                            (Let (some (implode (lit "v3")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "read_while"))),
                                          Ident
                                            («namespace».Long (implode (lit "Char"))
                                              («namespace».Short (implode (lit "isDigit"))))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "tl")))),
                                          Ident («namespace».Short (implode (lit "v42")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])
                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con none
                                          [Con (some («namespace».Short (implode (lit "Words"))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "num_from_dec_string_alt"))),
                                                    Ident («namespace».Short (implode (lit "v2")))]],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Locs"))))
                                                  [Ident («namespace».Short (implode (lit "v45"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "next_loc"))),
                                                            App (Arith ast.Add ast.IntT)
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (IntLit (int_of_num 1))]],
                                                        Ident («namespace».Short (implode (lit "v45")))]],
                                                Ident («namespace».Short (implode (lit "v1")))]]])]))
                            (If
                              (App (Test ast.Equal ast.CharT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "tl")))),
                                          Ident («namespace».Short (implode (lit "v42")))]],
                                  Lit (ast.Char (CHR 120))])
                              (Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "read_while"))),
                                            Ident («namespace».Short (implode (lit "ishexdigit")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "tl")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "tl")))),
                                                Ident («namespace».Short (implode (lit "v42")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Con (some («namespace».Short (implode (lit "Words"))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "num_from_hex_string_alt"))),
                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Locs"))))
                                                    [Ident («namespace».Short (implode (lit "v45"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "next_loc"))),
                                                              App (Arith ast.Add ast.IntT)
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "length")))),
                                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                                  Lit (IntLit (int_of_num 2))]],
                                                          Ident («namespace».Short (implode (lit "v45")))]],
                                                  Ident («namespace».Short (implode (lit "v4")))]]])]))
                              (Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Locs"))))
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "tl")))),
                                              Ident («namespace».Short (implode (lit "v42")))]]]]))))
                        (If
                          (Log Andalso
                            (Log Andalso
                              (App (Arith ast.Not BoolT)
                                [App Equality
                                    [Ident («namespace».Short (implode (lit "v42"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App (Test ast.Equal ast.CharT)
                                [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 48))]))
                            (App (Test ast.Equal ast.CharT)
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "hd")))),
                                    Ident («namespace».Short (implode (lit "v42")))],
                                Lit (ast.Char (CHR 120))]))
                          (Let (some (implode (lit "v9")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "read_while"))),
                                        Ident («namespace».Short (implode (lit "ishexdigit")))],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "tl")))),
                                        Ident («namespace».Short (implode (lit "v42")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])
                            (Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Numbers"))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "num_from_hex_string_alt"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Locs"))))
                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "length")))),
                                                              Ident («namespace».Short (implode (lit "v8")))]],
                                                      Ident («namespace».Short (implode (lit "v45")))]],
                                              Ident («namespace».Short (implode (lit "v7")))]]])]))
                          (Let (some (implode (lit "v12")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "read_while"))),
                                        Ident
                                          («namespace».Long (implode (lit "Char"))
                                            («namespace».Short (implode (lit "isDigit"))))],
                                    Ident («namespace».Short (implode (lit "v42")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []])
                            (Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Numbers"))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "num_from_dec_string_alt"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v43"))),
                                                      Ident («namespace».Short (implode (lit "v11")))]]],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Locs"))))
                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "length")))),
                                                              Ident («namespace».Short (implode (lit "v11")))]],
                                                      Ident («namespace».Short (implode (lit "v45")))]],
                                              Ident («namespace».Short (implode (lit "v10")))]]])]))))
                      (If
                        (Log Andalso
                          (Log Andalso
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 126))])
                            (App (Arith ast.Not BoolT)
                              [App Equality
                                  [Ident («namespace».Short (implode (lit "v42"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Char")) («namespace».Short (implode (lit "isDigit")))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  Ident («namespace».Short (implode (lit "v42")))]]))
                        (Let (some (implode (lit "v15")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "read_while"))),
                                      Ident
                                        («namespace».Long (implode (lit "Char"))
                                          («namespace».Short (implode (lit "isDigit"))))],
                                  Ident («namespace».Short (implode (lit "v42")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (Mat (Ident («namespace».Short (implode (lit "v15"))))
                            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con (some («namespace».Short (implode (lit "Numbers"))))
                                          [App (Arith ast.Sub ast.IntT)
                                              [Lit (IntLit (int_of_num 0)),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "num_from_dec_string_alt"))),
                                                    Ident («namespace».Short (implode (lit "v14")))]]],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "Locs"))))
                                              [Ident («namespace».Short (implode (lit "v45"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "next_loc"))),
                                                        App (Arith ast.Add ast.IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v14")))],
                                                            Lit (IntLit (int_of_num 1))]],
                                                    Ident («namespace».Short (implode (lit "v45")))]],
                                            Ident («namespace».Short (implode (lit "v13")))]]])]))
                        (If
                          (App (Test ast.Equal ast.CharT)
                            [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 39))])
                          (Let (some (implode (lit "v18")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "read_while"))),
                                        Ident («namespace».Short (implode (lit "isalphanumprime")))],
                                    Ident («namespace».Short (implode (lit "v42")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v18"))))
                              [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Others"))))
                                            [Ident («namespace».Short (implode (lit "v17")))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Locs"))))
                                                [Ident («namespace».Short (implode (lit "v45"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                                          Let (some (implode (lit "k")))
                                                            (App (Arith ast.Sub ast.IntT)
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v17")))],
                                                                Lit (IntLit (int_of_num 1))])
                                                            (If
                                                              (App (Test (Compare Lt) ast.IntT)
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Lit (IntLit (int_of_num 0))])
                                                              (Lit (IntLit (int_of_num 0)))
                                                              (Ident («namespace».Short (implode (lit "k")))))],
                                                      Ident («namespace».Short (implode (lit "v45")))]],
                                              Ident («namespace».Short (implode (lit "v16")))]]])]))
                          (If
                            (App (Test ast.Equal ast.CharT)
                              [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 34))])
                            (Let (some (implode (lit "v23")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "read_string"))),
                                          Ident («namespace».Short (implode (lit "v42")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "next_loc"))),
                                          Lit (IntLit (int_of_num 1))],
                                      Ident («namespace».Short (implode (lit "v45")))]])
                              (Mat (Ident («namespace».Short (implode (lit "v23"))))
                                [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                                      [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v22"))),
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "Locs"))))
                                                        [Ident («namespace».Short (implode (lit "v45"))),
                                                          Ident («namespace».Short (implode (lit "v20")))],
                                                      Ident («namespace».Short (implode (lit "v19")))]]])])]))
                            (If
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "isPrefix")))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (ast.Char (CHR 42)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 41)),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v43"))),
                                      Ident («namespace».Short (implode (lit "v42")))]])
                              (Con (some («namespace».Short (implode (lit "Some"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Locs"))))
                                            [Ident («namespace».Short (implode (lit "v45"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "next_loc"))),
                                                      Lit (IntLit (int_of_num 2))],
                                                  Ident («namespace».Short (implode (lit "v45")))]],
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "tl")))),
                                              Ident («namespace».Short (implode (lit "v42")))]]]])
                              (If
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "isPrefix")))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 35)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 34)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v43"))),
                                        Ident («namespace».Short (implode (lit "v42")))]])
                                (Let (some (implode (lit "v28")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "read_string"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "tl")))),
                                                  Ident («namespace».Short (implode (lit "v42")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "next_loc"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v45")))]])
                                  (Mat (Ident («namespace».Short (implode (lit "v28"))))
                                    [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                        Mat (Ident («namespace».Short (implode (lit "v26"))))
                                          [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "mkchars"))),
                                                          Ident («namespace».Short (implode (lit "v27")))],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "Locs"))))
                                                            [Ident («namespace».Short (implode (lit "v45"))),
                                                              Ident («namespace».Short (implode (lit "v25")))],
                                                          Ident («namespace».Short (implode (lit "v24")))]]])])]))
                                (If
                                  (App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "isPrefix")))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (ast.Char (CHR 35)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (ast.Char (CHR 40)),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v43"))),
                                          Ident («namespace».Short (implode (lit "v42")))]])
                                  (Let (some (implode (lit "v33")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "read_fficall"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "tl")))),
                                                    Ident («namespace».Short (implode (lit "v42")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "next_loc"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Ident («namespace».Short (implode (lit "v45")))]])
                                    (Mat (Ident («namespace».Short (implode (lit "v33"))))
                                      [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                          Mat (Ident («namespace».Short (implode (lit "v31"))))
                                            [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v32"))),
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "Locs"))))
                                                              [Ident («namespace».Short (implode (lit "v45"))),
                                                                Ident («namespace».Short (implode (lit "v30")))],
                                                            Ident («namespace».Short (implode (lit "v29")))]]])])]))
                                  (If
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "isPrefix")))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (ast.Char (CHR 40)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (ast.Char (CHR 42)),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v43"))),
                                            Ident («namespace».Short (implode (lit "v42")))]])
                                    (Mat
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "skip_comment"))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "tl")))),
                                                      Ident («namespace».Short (implode (lit "v42")))]],
                                              Lit (IntLit (int_of_num 0))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "next_loc"))),
                                                  Lit (IntLit (int_of_num 2))],
                                              Ident («namespace».Short (implode (lit "v45")))]])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Con (some («namespace».Short (implode (lit "Errors")))) [],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "Locs"))))
                                                        [Ident («namespace».Short (implode (lit "v45"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "next_loc"))),
                                                                  Lit (IntLit (int_of_num 2))],
                                                              Ident («namespace».Short (implode (lit "v45")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v36"))],
                                          Mat (Ident («namespace».Short (implode (lit "v36"))))
                                            [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "next_sym_alt"))),
                                                        Ident («namespace».Short (implode (lit "v35")))],
                                                    Ident («namespace».Short (implode (lit "v34")))])])])
                                    (If
                                      (App (Test ast.Equal ast.CharT)
                                        [Ident («namespace».Short (implode (lit "v43"))), Lit (ast.Char (CHR 95))])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Con (some («namespace».Short (implode (lit "Others"))))
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Lit (ast.Char (CHR 95)),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Locs"))))
                                                    [Ident («namespace».Short (implode (lit "v45"))),
                                                      Ident («namespace».Short (implode (lit "v45")))],
                                                  Ident («namespace».Short (implode (lit "v42")))]]])
                                      (Let (some (implode (lit "v41")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "read_ident"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v43"))),
                                                        Ident («namespace».Short (implode (lit "v42")))]],
                                                Ident («namespace».Short (implode (lit "v45")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []])
                                        (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                          [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                              Mat (Ident («namespace».Short (implode (lit "v39"))))
                                                [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v40"))),
                                                            Con none
                                                              [Con (some («namespace».Short (implode (lit "Locs"))))
                                                                  [Ident («namespace».Short (implode (lit "v45"))),
                                                                    Ident («namespace».Short (implode (lit "v38")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v37")))]]])])])))))))))))))]))]
    (implode (lit "next_sym_alt"))

/- HOL4: lexerProg_env_17 = write «next_sym_alt» next_sym_alt_v lexerProg_env_16 -/
def lexerProg_env_17 : sem_env v := write (implode (lit "next_sym_alt")) next_sym_alt_v lexerProg_env_16

/- HOL4: to_path_v =
  Recclosure (merge_env lexerProg_env_17 (merge_env from_cakeProg_env_206 init_env))
    [(«to_path»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «End»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Mod»)) [Var (Short «v2»); App Opapp [Var (Short «to_path»); Var (Short «v1»)]])])] «to_path» -/
def to_path_v : v :=
  Recclosure (merge_env lexerProg_env_17 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "to_path"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "End")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Mod"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "to_path"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "to_path"))

/- HOL4: lexerProg_env_18 = write «to_path» to_path_v lexerProg_env_17 -/
def lexerProg_env_18 : sem_env v := write (implode (lit "to_path")) to_path_v lexerProg_env_17

/- HOL4: token_of_sym_v =
  Closure (merge_env lexerProg_env_18 (merge_env from_cakeProg_env_206 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Strings»)) [Pvar «v1»],Con (SOME (Short «Stringt»)) [App Implode [Var (Short «v1»)]]);
        (Pcon (SOME (Short «Chars»)) [Pvar «v2»],Con (SOME (Short «Chart»)) [Var (Short «v2»)]);
        (Pcon (SOME (Short «Numbers»)) [Pvar «v3»],Con (SOME (Short «Intt»)) [Var (Short «v3»)]);
        (Pcon (SOME (Short «Words»)) [Pvar «v4»],Con (SOME (Short «Wordt»)) [Var (Short «v4»)]);
        (Pcon (SOME (Short «Longs»)) [Pvar «v7»; Pvar «v6»],
         Con (SOME (Short «Longidt»))
           [App Opapp
              [Var (Short «to_path»);
               App Opapp
                 [App Opapp [Var (Long «List» (Short «map»)); Fun «v5» (App Implode [Var (Short «v5»)])];
                  Var (Short «v7»)]]; App Implode [Var (Short «v6»)]]);
        (Pcon (SOME (Short «Ffis»)) [Pvar «v8»],Con (SOME (Short «Ffit»)) [App Implode [Var (Short «v8»)]]);
        (Pcon (SOME (Short «Others»)) [Pvar «v9»],App Opapp [Var (Short «get_token»); Var (Short «v9»)]);
        (Pcon (SOME (Short «Errors»)) [],Con (SOME (Short «Lexerrort»)) [])]) -/
def token_of_sym_v : v :=
  Closure (merge_env lexerProg_env_18 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Strings")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Stringt"))))
            [App Implode [Ident («namespace».Short (implode (lit "v1")))]]),
        (Pcon (some («namespace».Short (implode (lit "Chars")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Chart")))) [Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Short (implode (lit "Numbers")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Intt")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pcon (some («namespace».Short (implode (lit "Words")))) [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Wordt")))) [Ident («namespace».Short (implode (lit "v4")))]),
        (Pcon (some («namespace».Short (implode (lit "Longs")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "Longidt"))))
            [App Opapp
                [Ident («namespace».Short (implode (lit "to_path"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v5")) (App Implode [Ident («namespace».Short (implode (lit "v5")))])],
                      Ident («namespace».Short (implode (lit "v7")))]],
              App Implode [Ident («namespace».Short (implode (lit "v6")))]]),
        (Pcon (some («namespace».Short (implode (lit "Ffis")))) [Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "Ffit"))))
            [App Implode [Ident («namespace».Short (implode (lit "v8")))]]),
        (Pcon (some («namespace».Short (implode (lit "Others")))) [Pvar (implode (lit "v9"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "get_token"))), Ident («namespace».Short (implode (lit "v9")))]),
        (Pcon (some («namespace».Short (implode (lit "Errors")))) [],
          Con (some («namespace».Short (implode (lit "Lexerrort")))) [])])

/- HOL4: lexerProg_env_19 = write «token_of_sym» token_of_sym_v lexerProg_env_18 -/
def lexerProg_env_19 : sem_env v := write (implode (lit "token_of_sym")) token_of_sym_v lexerProg_env_18

/- HOL4: next_token_v =
  Closure (merge_env lexerProg_env_19 (merge_env from_cakeProg_env_206 init_env)) «v6»
    (Fun «v7»
       (Mat (App Opapp [App Opapp [Var (Short «next_sym_alt»); Var (Short «v6»)]; Var (Short «v7»)])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Some»))
                      [Con NONE
                         [App Opapp [Var (Short «token_of_sym»); Var (Short «v4»)];
                          Con NONE [Var (Short «v2»); Var (Short «v1»)]]])])])])) -/
def next_token_v : v :=
  Closure (merge_env lexerProg_env_19 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "next_sym_alt"))),
                Ident («namespace».Short (implode (lit "v6")))],
            Ident («namespace».Short (implode (lit "v7")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "token_of_sym"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]])])])]))

/- HOL4: lexerProg_env_20 = write «next_token» next_token_v lexerProg_env_19 -/
def lexerProg_env_20 : sem_env v := write (implode (lit "next_token")) next_token_v lexerProg_env_19

/- HOL4: lexer_fun_aux_v =
  Recclosure (merge_env lexerProg_env_20 (merge_env from_cakeProg_env_206 init_env))
    [(«lexer_fun_aux»,«v8»,
      Fun «v9»
        (Mat (App Opapp [App Opapp [Var (Short «next_token»); Var (Short «v8»)]; Var (Short «v9»)])
           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «Some»)) [Pvar «v7»],
             Mat (Var (Short «v7»))
               [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v4»))
                       [(Pcon (SOME (Short «Locs»)) [Pvar «v2»; Pvar «v1»],
                         Con (SOME (Short «::»))
                           [Con NONE [Var (Short «v6»); Con (SOME (Short «Locs»)) [Var (Short «v2»); Var (Short «v1»)]];
                            App Opapp
                              [App Opapp [Var (Short «lexer_fun_aux»); Var (Short «v3»)];
                               App Opapp [App Opapp [Var (Short «next_loc»); Lit (IntLit 1)]; Var (Short «v1»)]]])])])])]))]
    «lexer_fun_aux» -/
def lexer_fun_aux_v : v :=
  Recclosure (merge_env lexerProg_env_20 (merge_env from_cakeProg_env_206 init_env))
    [(implode (lit "lexer_fun_aux"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "next_token"))),
                    Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v9")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon (some («namespace».Short (implode (lit "Locs"))))
                                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v6"))),
                                          Con (some («namespace».Short (implode (lit "Locs"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "lexer_fun_aux"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "next_loc"))),
                                                  Lit (IntLit (int_of_num 1))],
                                              Ident («namespace».Short (implode (lit "v1")))]]])])])])]))]
    (implode (lit "lexer_fun_aux"))

/- HOL4: lexerProg_env_21 = write «lexer_fun_aux» lexer_fun_aux_v lexerProg_env_20 -/
def lexerProg_env_21 : sem_env v := write (implode (lit "lexer_fun_aux")) lexer_fun_aux_v lexerProg_env_20

/- HOL4: LOCATION_LOCN_TYPE init_loc init_loc_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env lexerProg_env_21 (merge_env from_cakeProg_env_206 init_env))
      (Con (SOME (Short «Posn»)) [Lit (IntLit 0); Lit (IntLit 0)]) (build_state (refs ++ refs') po') init_loc_v ∧
    (no_change_refs (Con (SOME (Short «Posn»)) [Lit (IntLit 0); Lit (IntLit 0)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def init_loc_v : v := (HOL.Aux.specPick fun x => LOCATION_LOCN_TYPE init_loc x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env lexerProg_env_21 (merge_env from_cakeProg_env_206 init_env))
          (Con (some («namespace».Short (implode (lit "Posn"))))
            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Posn"))))
              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]) →
          refs' = [])).val

/- HOL4: lexerProg_env_22 = write «init_loc» init_loc_v lexerProg_env_21 -/
def lexerProg_env_22 : sem_env v := write (implode (lit "init_loc")) init_loc_v lexerProg_env_21

/- HOL4: lexer_fun_v =
  Closure (merge_env lexerProg_env_22 (merge_env from_cakeProg_env_206 init_env)) «v1»
    (App Opapp [App Opapp [Var (Short «lexer_fun_aux»); Var (Short «v1»)]; Var (Short «init_loc»)]) -/
def lexer_fun_v : v :=
  Closure (merge_env lexerProg_env_22 (merge_env from_cakeProg_env_206 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "lexer_fun_aux"))), Ident («namespace».Short (implode (lit "v1")))],
        Ident («namespace».Short (implode (lit "init_loc")))])

/- HOL4: lexerProg_env_23 = write «lexer_fun» lexer_fun_v lexerProg_env_22 -/
def lexerProg_env_23 : sem_env v := write (implode (lit "lexer_fun")) lexer_fun_v lexerProg_env_22

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     TOKENS_PATH_TYPE (Mod x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Mod» 168 0)) [v2_1; v2_2] ∧ STRING_TYPE x_2_x1_1_ v2_1 ∧
       TOKENS_PATH_TYPE x_1_x1_2_ v2_2) ∧ ∀v. TOKENS_PATH_TYPE End v ⇔ v = Conv (SOME (TypeStamp «End» 168 1)) [] -/
def TOKENS_PATH_TYPE : path → semanticPrimitives.v → Prop
  | tokens.Mod x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Mod")) 168 0)) [v2_1, v2_2] ∧
        STRING_TYPE x_2_x1_1_ v2_1 ∧ TOKENS_PATH_TYPE x_1_x1_2_ v2_2
  | End, v => v = Conv (some (TypeStamp (implode (lit "End")) 168 1)) []

/- HOL4: (∀x_1_x1_1_ v.
     TOKENS_TOKEN_TYPE (WhitespaceT x_1_x1_1_) v ⇔
     ∃v68_1. v = Conv (SOME (TypeStamp «Whitespacet» 169 0)) [v68_1] ∧ NUM x_1_x1_1_ v68_1) ∧
  (∀v. TOKENS_TOKEN_TYPE NewlineT v ⇔ v = Conv (SOME (TypeStamp «Newlinet» 169 1)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LexErrorT v ⇔ v = Conv (SOME (TypeStamp «Lexerrort» 169 2)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE HashT v ⇔ v = Conv (SOME (TypeStamp «Hasht» 169 3)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LparT v ⇔ v = Conv (SOME (TypeStamp «Lpart» 169 4)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE RparT v ⇔ v = Conv (SOME (TypeStamp «Rpart» 169 5)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE StarT v ⇔ v = Conv (SOME (TypeStamp «Start» 169 6)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE CommaT v ⇔ v = Conv (SOME (TypeStamp «Commat» 169 7)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ArrowT v ⇔ v = Conv (SOME (TypeStamp «Arrowt» 169 8)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE DotsT v ⇔ v = Conv (SOME (TypeStamp «Dotst» 169 9)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ColonT v ⇔ v = Conv (SOME (TypeStamp «Colont» 169 10)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE SealT v ⇔ v = Conv (SOME (TypeStamp «Sealt» 169 11)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE SemicolonT v ⇔ v = Conv (SOME (TypeStamp «Semicolont» 169 12)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE EqualsT v ⇔ v = Conv (SOME (TypeStamp «Equalst» 169 13)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE DarrowT v ⇔ v = Conv (SOME (TypeStamp «Darrowt» 169 14)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LbrackT v ⇔ v = Conv (SOME (TypeStamp «Lbrackt» 169 15)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE RbrackT v ⇔ v = Conv (SOME (TypeStamp «Rbrackt» 169 16)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE UnderbarT v ⇔ v = Conv (SOME (TypeStamp «Underbart» 169 17)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LbraceT v ⇔ v = Conv (SOME (TypeStamp «Lbracet» 169 18)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE BarT v ⇔ v = Conv (SOME (TypeStamp «Bart» 169 19)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE RbraceT v ⇔ v = Conv (SOME (TypeStamp «Rbracet» 169 20)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE AndT v ⇔ v = Conv (SOME (TypeStamp «Andt» 169 21)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE AndalsoT v ⇔ v = Conv (SOME (TypeStamp «Andalsot» 169 22)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE AsT v ⇔ v = Conv (SOME (TypeStamp «Ast» 169 23)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE CaseT v ⇔ v = Conv (SOME (TypeStamp «Caset» 169 24)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE DatatypeT v ⇔ v = Conv (SOME (TypeStamp «Datatypet» 169 25)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ElseT v ⇔ v = Conv (SOME (TypeStamp «Elset» 169 26)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE EndT v ⇔ v = Conv (SOME (TypeStamp «Endt» 169 27)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE EqtypeT v ⇔ v = Conv (SOME (TypeStamp «Eqtypet» 169 28)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ExceptionT v ⇔ v = Conv (SOME (TypeStamp «Exceptiont» 169 29)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE FnT v ⇔ v = Conv (SOME (TypeStamp «Fnt» 169 30)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE FunT v ⇔ v = Conv (SOME (TypeStamp «Funt» 169 31)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE HandleT v ⇔ v = Conv (SOME (TypeStamp «Handlet» 169 32)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE IfT v ⇔ v = Conv (SOME (TypeStamp «Ift» 169 33)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE InT v ⇔ v = Conv (SOME (TypeStamp «Int» 169 34)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE IncludeT v ⇔ v = Conv (SOME (TypeStamp «Includet» 169 35)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LetT v ⇔ v = Conv (SOME (TypeStamp «Lett» 169 36)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE LocalT v ⇔ v = Conv (SOME (TypeStamp «Localt» 169 37)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE OfT v ⇔ v = Conv (SOME (TypeStamp «Oft» 169 38)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE OpT v ⇔ v = Conv (SOME (TypeStamp «Opt» 169 39)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE OpenT v ⇔ v = Conv (SOME (TypeStamp «Opent» 169 40)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE OrelseT v ⇔ v = Conv (SOME (TypeStamp «Orelset» 169 41)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE RaiseT v ⇔ v = Conv (SOME (TypeStamp «Raiset» 169 42)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE RecT v ⇔ v = Conv (SOME (TypeStamp «Rect» 169 43)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE SharingT v ⇔ v = Conv (SOME (TypeStamp «Sharingt» 169 44)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE SigT v ⇔ v = Conv (SOME (TypeStamp «Sigt» 169 45)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE SignatureT v ⇔ v = Conv (SOME (TypeStamp «Signaturet» 169 46)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE StructT v ⇔ v = Conv (SOME (TypeStamp «Structt» 169 47)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE StructureT v ⇔ v = Conv (SOME (TypeStamp «Structuret» 169 48)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ThenT v ⇔ v = Conv (SOME (TypeStamp «Thent» 169 49)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE TypeT v ⇔ v = Conv (SOME (TypeStamp «Typet» 169 50)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE ValT v ⇔ v = Conv (SOME (TypeStamp «Valt» 169 51)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE WhereT v ⇔ v = Conv (SOME (TypeStamp «Wheret» 169 52)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE WhileT v ⇔ v = Conv (SOME (TypeStamp «Whilet» 169 53)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE WithT v ⇔ v = Conv (SOME (TypeStamp «Witht» 169 54)) []) ∧
  (∀v. TOKENS_TOKEN_TYPE WithtypeT v ⇔ v = Conv (SOME (TypeStamp «Withtypet» 169 55)) []) ∧
  (∀x_2_x57_1_ v.
     TOKENS_TOKEN_TYPE (IntT x_2_x57_1_) v ⇔
     ∃v12_1. v = Conv (SOME (TypeStamp «Intt» 169 56)) [v12_1] ∧ INT x_2_x57_1_ v12_1) ∧
  (∀x_3_x58_1_ v.
     TOKENS_TOKEN_TYPE (HexintT x_3_x58_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Hexintt» 169 57)) [v11_1] ∧ STRING_TYPE x_3_x58_1_ v11_1) ∧
  (∀x_4_x59_1_ v.
     TOKENS_TOKEN_TYPE (WordT x_4_x59_1_) v ⇔
     ∃v10_1. v = Conv (SOME (TypeStamp «Wordt» 169 58)) [v10_1] ∧ NUM x_4_x59_1_ v10_1) ∧
  (∀x_5_x60_1_ v.
     TOKENS_TOKEN_TYPE (RealT x_5_x60_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Realt» 169 59)) [v9_1] ∧ STRING_TYPE x_5_x60_1_ v9_1) ∧
  (∀x_6_x61_1_ v.
     TOKENS_TOKEN_TYPE (StringT x_6_x61_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Stringt» 169 60)) [v8_1] ∧ STRING_TYPE x_6_x61_1_ v8_1) ∧
  (∀x_7_x62_1_ v.
     TOKENS_TOKEN_TYPE (CharT x_7_x62_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Chart» 169 61)) [v7_1] ∧ CHAR x_7_x62_1_ v7_1) ∧
  (∀x_8_x63_1_ v.
     TOKENS_TOKEN_TYPE (TyvarT x_8_x63_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Tyvart» 169 62)) [v6_1] ∧ STRING_TYPE x_8_x63_1_ v6_1) ∧
  (∀x_9_x64_1_ v.
     TOKENS_TOKEN_TYPE (AlphaT x_9_x64_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Alphat» 169 63)) [v5_1] ∧ STRING_TYPE x_9_x64_1_ v5_1) ∧
  (∀x_10_x65_1_ v.
     TOKENS_TOKEN_TYPE (SymbolT x_10_x65_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Symbolt» 169 64)) [v4_1] ∧ STRING_TYPE x_10_x65_1_ v4_1) ∧
  (∀x_12_x66_1_ x_11_x66_2_ v.
     TOKENS_TOKEN_TYPE (LongidT x_12_x66_1_ x_11_x66_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Longidt» 169 65)) [v3_1; v3_2] ∧ TOKENS_PATH_TYPE x_12_x66_1_ v3_1 ∧
       STRING_TYPE x_11_x66_2_ v3_2) ∧
  (∀x_13_x67_1_ v.
     TOKENS_TOKEN_TYPE (FFIT x_13_x67_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Ffit» 169 66)) [v2_1] ∧ STRING_TYPE x_13_x67_1_ v2_1) ∧
  ∀x_14_x68_1_ v.
    TOKENS_TOKEN_TYPE (REPLIDT x_14_x68_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Replidt» 169 67)) [v1_1] ∧ STRING_TYPE x_14_x68_1_ v1_1 -/
def TOKENS_TOKEN_TYPE : token → semanticPrimitives.v → Prop
  | WhitespaceT x_1_x1_1_, v =>
    ∃ v68_1, v = Conv (some (TypeStamp (implode (lit "Whitespacet")) 169 0)) [v68_1] ∧ NUM x_1_x1_1_ v68_1
  | NewlineT, v => v = Conv (some (TypeStamp (implode (lit "Newlinet")) 169 1)) []
  | LexErrorT, v => v = Conv (some (TypeStamp (implode (lit "Lexerrort")) 169 2)) []
  | HashT, v => v = Conv (some (TypeStamp (implode (lit "Hasht")) 169 3)) []
  | LparT, v => v = Conv (some (TypeStamp (implode (lit "Lpart")) 169 4)) []
  | RparT, v => v = Conv (some (TypeStamp (implode (lit "Rpart")) 169 5)) []
  | StarT, v => v = Conv (some (TypeStamp (implode (lit "Start")) 169 6)) []
  | CommaT, v => v = Conv (some (TypeStamp (implode (lit "Commat")) 169 7)) []
  | ArrowT, v => v = Conv (some (TypeStamp (implode (lit "Arrowt")) 169 8)) []
  | DotsT, v => v = Conv (some (TypeStamp (implode (lit "Dotst")) 169 9)) []
  | ColonT, v => v = Conv (some (TypeStamp (implode (lit "Colont")) 169 10)) []
  | SealT, v => v = Conv (some (TypeStamp (implode (lit "Sealt")) 169 11)) []
  | SemicolonT, v => v = Conv (some (TypeStamp (implode (lit "Semicolont")) 169 12)) []
  | EqualsT, v => v = Conv (some (TypeStamp (implode (lit "Equalst")) 169 13)) []
  | DarrowT, v => v = Conv (some (TypeStamp (implode (lit "Darrowt")) 169 14)) []
  | LbrackT, v => v = Conv (some (TypeStamp (implode (lit "Lbrackt")) 169 15)) []
  | RbrackT, v => v = Conv (some (TypeStamp (implode (lit "Rbrackt")) 169 16)) []
  | UnderbarT, v => v = Conv (some (TypeStamp (implode (lit "Underbart")) 169 17)) []
  | LbraceT, v => v = Conv (some (TypeStamp (implode (lit "Lbracet")) 169 18)) []
  | BarT, v => v = Conv (some (TypeStamp (implode (lit "Bart")) 169 19)) []
  | RbraceT, v => v = Conv (some (TypeStamp (implode (lit "Rbracet")) 169 20)) []
  | AndT, v => v = Conv (some (TypeStamp (implode (lit "Andt")) 169 21)) []
  | AndalsoT, v => v = Conv (some (TypeStamp (implode (lit "Andalsot")) 169 22)) []
  | AsT, v => v = Conv (some (TypeStamp (implode (lit "Ast")) 169 23)) []
  | CaseT, v => v = Conv (some (TypeStamp (implode (lit "Caset")) 169 24)) []
  | DatatypeT, v => v = Conv (some (TypeStamp (implode (lit "Datatypet")) 169 25)) []
  | ElseT, v => v = Conv (some (TypeStamp (implode (lit "Elset")) 169 26)) []
  | EndT, v => v = Conv (some (TypeStamp (implode (lit "Endt")) 169 27)) []
  | EqtypeT, v => v = Conv (some (TypeStamp (implode (lit "Eqtypet")) 169 28)) []
  | ExceptionT, v => v = Conv (some (TypeStamp (implode (lit "Exceptiont")) 169 29)) []
  | FnT, v => v = Conv (some (TypeStamp (implode (lit "Fnt")) 169 30)) []
  | FunT, v => v = Conv (some (TypeStamp (implode (lit "Funt")) 169 31)) []
  | HandleT, v => v = Conv (some (TypeStamp (implode (lit "Handlet")) 169 32)) []
  | IfT, v => v = Conv (some (TypeStamp (implode (lit "Ift")) 169 33)) []
  | InT, v => v = Conv (some (TypeStamp (implode (lit "Int")) 169 34)) []
  | IncludeT, v => v = Conv (some (TypeStamp (implode (lit "Includet")) 169 35)) []
  | LetT, v => v = Conv (some (TypeStamp (implode (lit "Lett")) 169 36)) []
  | LocalT, v => v = Conv (some (TypeStamp (implode (lit "Localt")) 169 37)) []
  | OfT, v => v = Conv (some (TypeStamp (implode (lit "Oft")) 169 38)) []
  | OpT, v => v = Conv (some (TypeStamp (implode (lit "Opt")) 169 39)) []
  | OpenT, v => v = Conv (some (TypeStamp (implode (lit "Opent")) 169 40)) []
  | OrelseT, v => v = Conv (some (TypeStamp (implode (lit "Orelset")) 169 41)) []
  | RaiseT, v => v = Conv (some (TypeStamp (implode (lit "Raiset")) 169 42)) []
  | RecT, v => v = Conv (some (TypeStamp (implode (lit "Rect")) 169 43)) []
  | SharingT, v => v = Conv (some (TypeStamp (implode (lit "Sharingt")) 169 44)) []
  | SigT, v => v = Conv (some (TypeStamp (implode (lit "Sigt")) 169 45)) []
  | SignatureT, v => v = Conv (some (TypeStamp (implode (lit "Signaturet")) 169 46)) []
  | StructT, v => v = Conv (some (TypeStamp (implode (lit "Structt")) 169 47)) []
  | StructureT, v => v = Conv (some (TypeStamp (implode (lit "Structuret")) 169 48)) []
  | ThenT, v => v = Conv (some (TypeStamp (implode (lit "Thent")) 169 49)) []
  | TypeT, v => v = Conv (some (TypeStamp (implode (lit "Typet")) 169 50)) []
  | ValT, v => v = Conv (some (TypeStamp (implode (lit "Valt")) 169 51)) []
  | WhereT, v => v = Conv (some (TypeStamp (implode (lit "Wheret")) 169 52)) []
  | WhileT, v => v = Conv (some (TypeStamp (implode (lit "Whilet")) 169 53)) []
  | WithT, v => v = Conv (some (TypeStamp (implode (lit "Witht")) 169 54)) []
  | WithtypeT, v => v = Conv (some (TypeStamp (implode (lit "Withtypet")) 169 55)) []
  | tokens.IntT x_2_x57_1_, v =>
    ∃ v12_1, v = Conv (some (TypeStamp (implode (lit "Intt")) 169 56)) [v12_1] ∧ INT x_2_x57_1_ v12_1
  | HexintT x_3_x58_1_, v =>
    ∃ v11_1, v = Conv (some (TypeStamp (implode (lit "Hexintt")) 169 57)) [v11_1] ∧ STRING_TYPE x_3_x58_1_ v11_1
  | WordT x_4_x59_1_, v =>
    ∃ v10_1, v = Conv (some (TypeStamp (implode (lit "Wordt")) 169 58)) [v10_1] ∧ NUM x_4_x59_1_ v10_1
  | RealT x_5_x60_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Realt")) 169 59)) [v9_1] ∧ STRING_TYPE x_5_x60_1_ v9_1
  | StringT x_6_x61_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Stringt")) 169 60)) [v8_1] ∧ STRING_TYPE x_6_x61_1_ v8_1
  | tokens.CharT x_7_x62_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Chart")) 169 61)) [v7_1] ∧ CHAR x_7_x62_1_ v7_1
  | TyvarT x_8_x63_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Tyvart")) 169 62)) [v6_1] ∧ STRING_TYPE x_8_x63_1_ v6_1
  | AlphaT x_9_x64_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Alphat")) 169 63)) [v5_1] ∧ STRING_TYPE x_9_x64_1_ v5_1
  | SymbolT x_10_x65_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Symbolt")) 169 64)) [v4_1] ∧ STRING_TYPE x_10_x65_1_ v4_1
  | LongidT x_12_x66_1_ x_11_x66_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Longidt")) 169 65)) [v3_1, v3_2] ∧
        TOKENS_PATH_TYPE x_12_x66_1_ v3_1 ∧ STRING_TYPE x_11_x66_2_ v3_2
  | FFIT x_13_x67_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Ffit")) 169 66)) [v2_1] ∧ STRING_TYPE x_13_x67_1_ v2_1
  | REPLIDT x_14_x68_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Replidt")) 169 67)) [v1_1] ∧ STRING_TYPE x_14_x68_1_ v1_1

/- HOL4: lexerProg_env_24 = write_mod «lexerProg» lexerProg_env_23 from_cakeProg_env_206 -/
def lexerProg_env_24 : sem_env v :=
  write_mod (implode (lit "lexerProg")) lexerProg_env_23 from_cakeProg_env_206

/- HOL4: (∀x_1_x1_1_ v.
     LEXER_FUN_SYMBOL_TYPE (StringS x_1_x1_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Strings» 170 0)) [v8_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v8_1) ∧
  (∀x_2_x2_1_ v.
     LEXER_FUN_SYMBOL_TYPE (CharS x_2_x2_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Chars» 170 1)) [v7_1] ∧ CHAR x_2_x2_1_ v7_1) ∧
  (∀x_3_x3_1_ v.
     LEXER_FUN_SYMBOL_TYPE (NumberS x_3_x3_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Numbers» 170 2)) [v6_1] ∧ INT x_3_x3_1_ v6_1) ∧
  (∀x_4_x4_1_ v.
     LEXER_FUN_SYMBOL_TYPE (WordS x_4_x4_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Words» 170 3)) [v5_1] ∧ NUM x_4_x4_1_ v5_1) ∧
  (∀x_6_x5_1_ x_5_x5_2_ v.
     LEXER_FUN_SYMBOL_TYPE (LongS x_6_x5_1_ x_5_x5_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Longs» 170 4)) [v4_1; v4_2] ∧ LIST_TYPE (LIST_TYPE CHAR) x_6_x5_1_ v4_1 ∧
       LIST_TYPE CHAR x_5_x5_2_ v4_2) ∧
  (∀x_7_x6_1_ v.
     LEXER_FUN_SYMBOL_TYPE (FFIS x_7_x6_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Ffis» 170 5)) [v3_1] ∧ LIST_TYPE CHAR x_7_x6_1_ v3_1) ∧
  (∀x_8_x7_1_ v.
     LEXER_FUN_SYMBOL_TYPE (OtherS x_8_x7_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Others» 170 6)) [v2_1] ∧ LIST_TYPE CHAR x_8_x7_1_ v2_1) ∧
  ∀v. LEXER_FUN_SYMBOL_TYPE ErrorS v ⇔ v = Conv (SOME (TypeStamp «Errors» 170 7)) [] -/
def LEXER_FUN_SYMBOL_TYPE : symbol → semanticPrimitives.v → Prop
  | StringS x_1_x1_1_, v =>
    ∃ v8_1, v = Conv (some (TypeStamp (implode (lit "Strings")) 170 0)) [v8_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v8_1
  | CharS x_2_x2_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Chars")) 170 1)) [v7_1] ∧ CHAR x_2_x2_1_ v7_1
  | NumberS x_3_x3_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Numbers")) 170 2)) [v6_1] ∧ INT x_3_x3_1_ v6_1
  | WordS x_4_x4_1_, v =>
    ∃ v5_1, v = Conv (some (TypeStamp (implode (lit "Words")) 170 3)) [v5_1] ∧ NUM x_4_x4_1_ v5_1
  | LongS x_6_x5_1_ x_5_x5_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Longs")) 170 4)) [v4_1, v4_2] ∧
        LIST_TYPE (LIST_TYPE CHAR) x_6_x5_1_ v4_1 ∧ LIST_TYPE CHAR x_5_x5_2_ v4_2
  | FFIS x_7_x6_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Ffis")) 170 5)) [v3_1] ∧ LIST_TYPE CHAR x_7_x6_1_ v3_1
  | OtherS x_8_x7_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Others")) 170 6)) [v2_1] ∧ LIST_TYPE CHAR x_8_x7_1_ v2_1
  | ErrorS, v => v = Conv (some (TypeStamp (implode (lit "Errors")) 170 7)) []

end lexerProg
