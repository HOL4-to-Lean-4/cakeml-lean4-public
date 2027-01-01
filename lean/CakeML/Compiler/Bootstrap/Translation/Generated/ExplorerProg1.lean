import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DisplayLang
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.JsonLang
import CakeML.Compiler.Bootstrap.Translation.DecProg
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BackendRecordSizes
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
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.DecProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace explorerProg
open HOL
open AstProg (LIT_TYPE OP_TYPE)
open ast (Andalso Arith BoolT CharT Compare Equality Explode FromTo Geq Ident Implode IntLit IntT Leq ListAppend Log Lt Opapp RoundDown StrLit Strcat Test W64 W8 WordT arith div_round lop opb prim_type test word_size)
open backend_common (BVI_Worker Metadata MustInline Stub annotation metadata tra)
open dataLang (Assign Call Force MakeSpace Move Return Skip prog)
open decProg (decProg_env_4)
open displayLang (Item Tuple sExp)
open flatLang (El GlobalVarAlloc GlobalVarInit GlobalVarLookup Handle LenEq Letrec Pany Pas Plit Pref Src TagLenEq Var_local)
open hol_baseProg (SPTREE_SPT_TYPE)
open jsonLang (Null Object obj)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)
open std_prelude (OPTION_TYPE)

/- HOL4: num_to_hex_digit_v =
  Closure (merge_env empty_env (merge_env decProg_env_4 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 10)])
       (Con (SOME (Short «::»))
          [App (FromTo IntT CharT) [App (Arith Add IntT) [Lit (IntLit 48); Var (Short «v1»)]];
           Con (SOME (Short «[]»)) []])
       (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
          (Con (SOME (Short «::»))
             [App (FromTo IntT CharT) [App (Arith Add IntT) [Lit (IntLit 55); Var (Short «v1»)]];
              Con (SOME (Short «[]»)) []]) (Con (SOME (Short «[]»)) []))) -/
def num_to_hex_digit_v : v :=
  Closure (merge_env empty_env (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.If
      (ast.App (Test (Compare Lt) IntT)
        [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 10))])
      (ast.Con (some («namespace».Short (implode (lit "::"))))
        [ast.App (FromTo IntT CharT)
            [ast.App (Arith ast.Add IntT)
                [ast.Lit (IntLit (int_of_num 48)), Ident («namespace».Short (implode (lit "v1")))]],
          ast.Con (some («namespace».Short (implode (lit "[]")))) []])
      (ast.If
        (ast.App (Test (Compare Lt) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 16))])
        (ast.Con (some («namespace».Short (implode (lit "::"))))
          [ast.App (FromTo IntT CharT)
              [ast.App (Arith ast.Add IntT)
                  [ast.Lit (IntLit (int_of_num 55)), Ident («namespace».Short (implode (lit "v1")))]],
            ast.Con (some («namespace».Short (implode (lit "[]")))) []])
        (ast.Con (some («namespace».Short (implode (lit "[]")))) [])))

/- HOL4: explorerProg_env = write «num_to_hex_digit» num_to_hex_digit_v empty_env -/
def explorerProg_env : sem_env v := write (implode (lit "num_to_hex_digit")) num_to_hex_digit_v empty_env

/- HOL4: printable_v =
  Closure (merge_env explorerProg_env (merge_env decProg_env_4 init_env)) «v1»
    (Log Andalso (App (Test (Compare Geq) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 32)])
       (Log Andalso (App (Test (Compare Lt) IntT) [App (FromTo CharT IntT) [Var (Short «v1»)]; Lit (IntLit 127)])
          (Log Andalso (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\"")]])
             (App (Arith Not BoolT) [App (Test Equal CharT) [Var (Short «v1»); Lit (Char #"\\")]])))) -/
def printable_v : v :=
  Closure (merge_env explorerProg_env (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (Log Andalso
      (ast.App (Test (Compare Geq) IntT)
        [ast.App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))],
          ast.Lit (IntLit (int_of_num 32))])
      (Log Andalso
        (ast.App (Test (Compare Lt) IntT)
          [ast.App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v1")))],
            ast.Lit (IntLit (int_of_num 127))])
        (Log Andalso
          (ast.App (Arith ast.Not BoolT)
            [ast.App (Test ast.Equal CharT)
                [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (ast.Char (CHR 34))]])
          (ast.App (Arith ast.Not BoolT)
            [ast.App (Test ast.Equal CharT)
                [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (ast.Char (CHR 92))]]))))

/- HOL4: explorerProg_env_0 = write «printable» printable_v explorerProg_env -/
def explorerProg_env_0 : sem_env v := write (implode (lit "printable")) printable_v explorerProg_env

/- HOL4: n_rev_hex_digs_v =
  Recclosure (merge_env explorerProg_env_0 (merge_env decProg_env_4 init_env))
    [(«n_rev_hex_digs»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (App ListAppend
              [App Opapp
                 [Var (Short «num_to_hex_digit»); App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 16)]];
               App Opapp
                 [App Opapp
                    [Var (Short «n_rev_hex_digs»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 16)]]])))]
    «n_rev_hex_digs» -/
def n_rev_hex_digs_v : v :=
  Recclosure (merge_env explorerProg_env_0 (merge_env decProg_env_4 init_env))
    [(implode (lit "n_rev_hex_digs"), implode (lit "v1"),
        ast.Fun (implode (lit "v2"))
          (ast.If
            (ast.App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 0))])
            (ast.Con (some («namespace».Short (implode (lit "[]")))) [])
            (ast.App ListAppend
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "num_to_hex_digit"))),
                    ast.App (Arith (ast.Mod RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 16))]],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "n_rev_hex_digs"))),
                        ast.Let (some (implode (lit "k")))
                          (ast.App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 1))])
                          (ast.If
                            (ast.App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                            (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    ast.App (Arith (ast.Div RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 16))]]])))]
    (implode (lit "n_rev_hex_digs"))

/- HOL4: explorerProg_env_1 = write «n_rev_hex_digs» n_rev_hex_digs_v explorerProg_env_0 -/
def explorerProg_env_1 : sem_env v :=
  write (implode (lit "n_rev_hex_digs")) n_rev_hex_digs_v explorerProg_env_0

/- HOL4: encode_str_v =
  Closure (merge_env explorerProg_env_1 (merge_env decProg_env_4 init_env)) «v4»
    (Fun «v3»
       (Let (SOME «v2») (App Explode [Var (Short «v3»)])
          (If (App Opapp [App Opapp [Var (Long «List» (Short «all»)); Var (Short «printable»)]; Var (Short «v2»)])
             (Var (Short «v3»))
             (App Strcat
                [App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «map»));
                       Fun «v1»
                         (If (App Opapp [Var (Short «printable»); Var (Short «v1»)])
                            (App Implode [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]])
                            (If (Var (Short «v4»))
                               (App Implode
                                  [App ListAppend
                                     [Con (SOME (Short «::»))
                                        [Lit (Char #"\\");
                                         Con (SOME (Short «::»)) [Lit (Char #"u"); Con (SOME (Short «[]»)) []]];
                                      App Opapp
                                        [Var (Long «List» (Short «rev»));
                                         App Opapp
                                           [App Opapp [Var (Short «n_rev_hex_digs»); Lit (IntLit 4)];
                                            App (FromTo CharT IntT) [Var (Short «v1»)]]]]])
                               (App Strcat
                                  [Con (SOME (Short «::»))
                                     [Lit (StrLit «\\»);
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [Var (Long «Int» (Short «toString»));
                                            App (FromTo CharT IntT) [Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]]])))];
                    Var (Short «v2»)]])))) -/
def encode_str_v : v :=
  Closure (merge_env explorerProg_env_1 (merge_env decProg_env_4 init_env)) (implode (lit "v4"))
    (ast.Fun (implode (lit "v3"))
      (ast.Let (some (implode (lit "v2"))) (ast.App Explode [Ident («namespace».Short (implode (lit "v3")))])
        (ast.If
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                  Ident («namespace».Short (implode (lit "printable")))],
              Ident («namespace».Short (implode (lit "v2")))])
          (Ident («namespace».Short (implode (lit "v3"))))
          (ast.App Strcat
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      ast.Fun (implode (lit "v1"))
                        (ast.If
                          (ast.App Opapp
                            [Ident («namespace».Short (implode (lit "printable"))),
                              Ident («namespace».Short (implode (lit "v1")))])
                          (ast.App Implode
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (ast.If (Ident («namespace».Short (implode (lit "v4"))))
                            (ast.App Implode
                              [ast.App ListAppend
                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Lit (ast.Char (CHR 92)),
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Lit (ast.Char (CHR 117)),
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "n_rev_hex_digs"))),
                                                ast.Lit (IntLit (int_of_num 4))],
                                            ast.App (FromTo CharT IntT)
                                              [Ident («namespace».Short (implode (lit "v1")))]]]]])
                            (ast.App Strcat
                              [ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (StrLit (implode (lit "\\"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "Int"))
                                                («namespace».Short (implode (lit "toString")))),
                                            ast.App (FromTo CharT IntT)
                                              [Ident («namespace».Short (implode (lit "v1")))]],
                                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])))],
                  Ident («namespace».Short (implode (lit "v2")))]]))))

/- HOL4: explorerProg_env_2 = write «encode_str» encode_str_v explorerProg_env_1 -/
def explorerProg_env_2 : sem_env v := write (implode (lit "encode_str")) encode_str_v explorerProg_env_1

/- HOL4: concat_with_v =
  Recclosure (merge_env explorerProg_env_2 (merge_env decProg_env_4 init_env))
    [(«concat_with»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «List»)) [Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «Append»))
                   [Var (Short «v4»);
                    Con (SOME (Short «Append»))
                      [Var (Short «v6»);
                       App Opapp
                         [App Opapp
                            [Var (Short «concat_with»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]];
                          Var (Short «v6»)]]])])]))] «concat_with» -/
def concat_with_v : v :=
  Recclosure (merge_env explorerProg_env_2 (merge_env decProg_env_4 init_env))
    [(implode (lit "concat_with"), implode (lit "v5"),
        ast.Fun (implode (lit "v6"))
          (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                ast.Con (some («namespace».Short (implode (lit "List"))))
                  [ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
              (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                  [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v4")))),
                    (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                        [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                      ast.Con (some («namespace».Short (implode (lit "Append"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          ast.Con (some («namespace».Short (implode (lit "Append"))))
                            [Ident («namespace».Short (implode (lit "v6"))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "concat_with"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v6")))]]])])]))]
    (implode (lit "concat_with"))

/- HOL4: explorerProg_env_3 = write «concat_with» concat_with_v explorerProg_env_2 -/
def explorerProg_env_3 : sem_env v := write (implode (lit "concat_with")) concat_with_v explorerProg_env_2

/- HOL4: explorerProg_env_4 =
  write_cons «Null» (0,TypeStamp «Null» 75 5)
    (write_cons «Bool» (1,TypeStamp «Bool» 75 4)
       (write_cons «Int» (1,TypeStamp «Int» 75 3)
          (write_cons «String» (1,TypeStamp «String» 75 2)
             (write_cons «Array» (1,TypeStamp «Array» 75 1)
                (write_cons «Object» (1,TypeStamp «Object» 75 0) explorerProg_env_3))))) -/
def explorerProg_env_4 : sem_env v :=
  write_cons (implode (lit "Null")) (0, TypeStamp (implode (lit "Null")) 75 5)
    (write_cons (implode (lit "Bool")) (1, TypeStamp (implode (lit "Bool")) 75 4)
      (write_cons (implode (lit "Int")) (1, TypeStamp (implode (lit "Int")) 75 3)
        (write_cons (implode (lit "String")) (1, TypeStamp (implode (lit "String")) 75 2)
          (write_cons (implode (lit "Array")) (1, TypeStamp (implode (lit "Array")) 75 1)
            (write_cons (implode (lit "Object")) (1, TypeStamp (implode (lit "Object")) 75 0) explorerProg_env_3)))))

/- HOL4: json_to_mlstring_v =
  Recclosure (merge_env explorerProg_env_4 (merge_env decProg_env_4 init_env))
    [(«json_to_mlstring»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Object»)) [Pvar «v2»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «Append»))
               [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «{»); Con (SOME (Short «[]»)) []]];
                App Opapp
                  [App Opapp
                     [Var (Short «concat_with»);
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «mem_to_string»); Var (Short «v1»)])]; Var (Short «v2»)]];
                   Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «,»); Con (SOME (Short «[]»)) []]]]];
             Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «}»); Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Array»)) [Pvar «v4»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «Append»))
               [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «[»); Con (SOME (Short «[]»)) []]];
                App Opapp
                  [App Opapp
                     [Var (Short «concat_with»);
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v3» (App Opapp [Var (Short «json_to_mlstring»); Var (Short «v3»)])]; Var (Short «v4»)]];
                   Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «,»); Con (SOME (Short «[]»)) []]]]];
             Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «String»)) [Pvar «v5»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [Lit (StrLit «\"»);
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «encode_str»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                      Var (Short «v5»)]; Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Int»)) [Pvar «v6»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Bool»)) [Pvar «v7»],
          If (Var (Short «v7»))
            (Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «true»); Con (SOME (Short «[]»)) []]])
            (Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «false»); Con (SOME (Short «[]»)) []]]));
         (Pcon (SOME (Short «Null»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «null»); Con (SOME (Short «[]»)) []]])]);
     («mem_to_string»,«v4»,
      Let (SOME «v3») (Var (Short «v4»))
        (Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Append»))
               [Con (SOME (Short «List»))
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «\"»);
                      Con (SOME (Short «::»))
                        [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\":»); Con (SOME (Short «[]»)) []]]]];
                App Opapp [Var (Short «json_to_mlstring»); Var (Short «v1»)]])]))] «json_to_mlstring» -/
def json_to_mlstring_v : v :=
  Recclosure (merge_env explorerProg_env_4 (merge_env decProg_env_4 init_env))
    [(implode (lit "json_to_mlstring"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Object")))) [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Append"))))
                [ast.Con (some («namespace».Short (implode (lit "Append"))))
                    [ast.Con (some («namespace».Short (implode (lit "List"))))
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "{"))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "concat_with"))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      ast.Fun (implode (lit "v1"))
                                        (ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "mem_to_string"))),
                                            Ident («namespace».Short (implode (lit "v1")))])],
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "List"))))
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit ","))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  ast.Con (some («namespace».Short (implode (lit "List"))))
                    [ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit "}"))),
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Array")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Append"))))
                [ast.Con (some («namespace».Short (implode (lit "Append"))))
                    [ast.Con (some («namespace».Short (implode (lit "List"))))
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "["))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "concat_with"))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      ast.Fun (implode (lit "v3"))
                                        (ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "json_to_mlstring"))),
                                            Ident («namespace».Short (implode (lit "v3")))])],
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          ast.Con (some («namespace».Short (implode (lit "List"))))
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit ","))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  ast.Con (some («namespace».Short (implode (lit "List"))))
                    [ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit "]"))),
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "String")))) [ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "\""))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "encode_str"))),
                                  ast.App (Test (Compare Leq) IntT)
                                    [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "\""))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Int")))) [ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Bool")))) [ast.Pvar (implode (lit "v7"))],
              ast.If (Ident («namespace».Short (implode (lit "v7"))))
                (ast.Con (some («namespace».Short (implode (lit "List"))))
                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (StrLit (implode (lit "true"))),
                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])
                (ast.Con (some («namespace».Short (implode (lit "List"))))
                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (StrLit (implode (lit "false"))),
                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])),
            (ast.Pcon (some («namespace».Short (implode (lit "Null")))) [],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "null"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "mem_to_string"), implode (lit "v4"),
        ast.Let (some (implode (lit "v3"))) (Ident («namespace».Short (implode (lit "v4"))))
          (ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                ast.Con (some («namespace».Short (implode (lit "Append"))))
                  [ast.Con (some («namespace».Short (implode (lit "List"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (StrLit (implode (lit "\""))),
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (StrLit (implode (lit "\":"))),
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "json_to_mlstring"))),
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "json_to_mlstring"))

/- HOL4: mem_to_string_v =
  Recclosure (merge_env explorerProg_env_4 (merge_env decProg_env_4 init_env))
    [(«json_to_mlstring»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Object»)) [Pvar «v2»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «Append»))
               [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «{»); Con (SOME (Short «[]»)) []]];
                App Opapp
                  [App Opapp
                     [Var (Short «concat_with»);
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v1» (App Opapp [Var (Short «mem_to_string»); Var (Short «v1»)])]; Var (Short «v2»)]];
                   Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «,»); Con (SOME (Short «[]»)) []]]]];
             Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «}»); Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Array»)) [Pvar «v4»],
          Con (SOME (Short «Append»))
            [Con (SOME (Short «Append»))
               [Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «[»); Con (SOME (Short «[]»)) []]];
                App Opapp
                  [App Opapp
                     [Var (Short «concat_with»);
                      App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «map»));
                            Fun «v3» (App Opapp [Var (Short «json_to_mlstring»); Var (Short «v3»)])]; Var (Short «v4»)]];
                   Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «,»); Con (SOME (Short «[]»)) []]]]];
             Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «]»); Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «String»)) [Pvar «v5»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [Lit (StrLit «\"»);
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «encode_str»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                      Var (Short «v5»)]; Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Int»)) [Pvar «v6»],
          Con (SOME (Short «List»))
            [Con (SOME (Short «::»))
               [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Bool»)) [Pvar «v7»],
          If (Var (Short «v7»))
            (Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «true»); Con (SOME (Short «[]»)) []]])
            (Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «false»); Con (SOME (Short «[]»)) []]]));
         (Pcon (SOME (Short «Null»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Lit (StrLit «null»); Con (SOME (Short «[]»)) []]])]);
     («mem_to_string»,«v4»,
      Let (SOME «v3») (Var (Short «v4»))
        (Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Append»))
               [Con (SOME (Short «List»))
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «\"»);
                      Con (SOME (Short «::»))
                        [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «\":»); Con (SOME (Short «[]»)) []]]]];
                App Opapp [Var (Short «json_to_mlstring»); Var (Short «v1»)]])]))] «mem_to_string» -/
def mem_to_string_v : v :=
  Recclosure (merge_env explorerProg_env_4 (merge_env decProg_env_4 init_env))
    [(implode (lit "json_to_mlstring"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Object")))) [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Append"))))
                [ast.Con (some («namespace».Short (implode (lit "Append"))))
                    [ast.Con (some («namespace».Short (implode (lit "List"))))
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "{"))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "concat_with"))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      ast.Fun (implode (lit "v1"))
                                        (ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "mem_to_string"))),
                                            Ident («namespace».Short (implode (lit "v1")))])],
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "List"))))
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit ","))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  ast.Con (some («namespace».Short (implode (lit "List"))))
                    [ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit "}"))),
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Array")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Append"))))
                [ast.Con (some («namespace».Short (implode (lit "Append"))))
                    [ast.Con (some («namespace».Short (implode (lit "List"))))
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "["))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "concat_with"))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      ast.Fun (implode (lit "v3"))
                                        (ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "json_to_mlstring"))),
                                            Ident («namespace».Short (implode (lit "v3")))])],
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          ast.Con (some («namespace».Short (implode (lit "List"))))
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit ","))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  ast.Con (some («namespace».Short (implode (lit "List"))))
                    [ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit "]"))),
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "String")))) [ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "\""))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "encode_str"))),
                                  ast.App (Test (Compare Leq) IntT)
                                    [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "\""))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Int")))) [ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Bool")))) [ast.Pvar (implode (lit "v7"))],
              ast.If (Ident («namespace».Short (implode (lit "v7"))))
                (ast.Con (some («namespace».Short (implode (lit "List"))))
                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (StrLit (implode (lit "true"))),
                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])
                (ast.Con (some («namespace».Short (implode (lit "List"))))
                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (StrLit (implode (lit "false"))),
                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]])),
            (ast.Pcon (some («namespace».Short (implode (lit "Null")))) [],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Lit (StrLit (implode (lit "null"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "mem_to_string"), implode (lit "v4"),
        ast.Let (some (implode (lit "v3"))) (Ident («namespace».Short (implode (lit "v4"))))
          (ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                ast.Con (some («namespace».Short (implode (lit "Append"))))
                  [ast.Con (some («namespace».Short (implode (lit "List"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (StrLit (implode (lit "\""))),
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Lit (StrLit (implode (lit "\":"))),
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "json_to_mlstring"))),
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "mem_to_string"))

/- HOL4: explorerProg_env_5 =
  write «json_to_mlstring» json_to_mlstring_v (write «mem_to_string» mem_to_string_v explorerProg_env_4) -/
def explorerProg_env_5 : sem_env v :=
  write (implode (lit "json_to_mlstring")) json_to_mlstring_v
    (write (implode (lit "mem_to_string")) mem_to_string_v explorerProg_env_4)

/- HOL4: explorerProg_env_6 =
  write_cons «None_1» (0,TypeStamp «None_1» 76 3)
    (write_cons «Union» (2,TypeStamp «Union» 76 2)
       (write_cons «Cons» (2,TypeStamp «Cons» 76 1)
          (write_cons «Sourceloc» (4,TypeStamp «Sourceloc» 76 0) explorerProg_env_5))) -/
def explorerProg_env_6 : sem_env v :=
  write_cons (implode (lit "None_1")) (0, TypeStamp (implode (lit "None_1")) 76 3)
    (write_cons (implode (lit "Union")) (2, TypeStamp (implode (lit "Union")) 76 2)
      (write_cons (implode (lit "Cons")) (2, TypeStamp (implode (lit "Cons")) 76 1)
        (write_cons (implode (lit "Sourceloc")) (4, TypeStamp (implode (lit "Sourceloc")) 76 0) explorerProg_env_5)))

/- HOL4: explorerProg_env_7 =
  write_cons «List_1» (1,TypeStamp «List_1» 77 3)
    (write_cons «Tuple» (1,TypeStamp «Tuple» 77 2)
       (write_cons «String_1» (1,TypeStamp «String_1» 77 1)
          (write_cons «Item» (3,TypeStamp «Item» 77 0) explorerProg_env_6))) -/
def explorerProg_env_7 : sem_env v :=
  write_cons (implode (lit "List_1")) (1, TypeStamp (implode (lit "List_1")) 77 3)
    (write_cons (implode (lit "Tuple")) (1, TypeStamp (implode (lit "Tuple")) 77 2)
      (write_cons (implode (lit "String_1")) (1, TypeStamp (implode (lit "String_1")) 77 1)
        (write_cons (implode (lit "Item")) (3, TypeStamp (implode (lit "Item")) 77 0) explorerProg_env_6)))

/- HOL4: display_to_str_tree_list_v =
  Recclosure (merge_env explorerProg_env_7 (merge_env decProg_env_4 init_env))
    [(«display_to_str_tree»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Item»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Sexp» (Short «Trees»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Str»))) [Var (Short «v2»)];
                App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v1»)]]]);
         (Pcon (SOME (Short «String_1»)) [Pvar «v4»],Con (SOME (Long «Sexp» (Short «Str»))) [Var (Short «v4»)]);
         (Pcon (SOME (Short «Tuple»)) [Pvar «v5»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)])
            (Con (SOME (Long «Sexp» (Short «Str»))) [Lit (StrLit «()»)])
            (Con (SOME (Long «Sexp» (Short «Trees»)))
               [App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v5»)]]));
         (Pcon (SOME (Short «List_1»)) [Pvar «v7»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v7»)])
            (Con (SOME (Long «Sexp» (Short «Str»))) [Lit (StrLit «()»)])
            (Con (SOME (Long «Sexp» (Short «Trees»)))
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v6» (Con (SOME (Long «Sexp» (Short «Grabline»))) [Var (Short «v6»)])];
                   App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v7»)]]]))]);
     («display_to_str_tree_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «display_to_str_tree»); Var (Short «v2»)];
             App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v1»)]])])] «display_to_str_tree_list» -/
def display_to_str_tree_list_v : v :=
  Recclosure (merge_env explorerProg_env_7 (merge_env decProg_env_4 init_env))
    [(implode (lit "display_to_str_tree"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Item"))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "String_1")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                [Ident («namespace».Short (implode (lit "v4")))]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tuple")))) [ast.Pvar (implode (lit "v5"))],
              ast.If
                (ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                  [ast.Lit (StrLit (implode (lit "()")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                        Ident («namespace».Short (implode (lit "v5")))]])),
            (ast.Pcon (some («namespace».Short (implode (lit "List_1")))) [ast.Pvar (implode (lit "v7"))],
              ast.If
                (ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                  [ast.Lit (StrLit (implode (lit "()")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                  [ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            ast.Fun (implode (lit "v6"))
                              (ast.Con
                                (some
                                  («namespace».Long (implode (lit "Sexp"))
                                    («namespace».Short (implode (lit "Grabline")))))
                                [Ident («namespace».Short (implode (lit "v6")))])],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                            Ident («namespace».Short (implode (lit "v7")))]]]))]),
      (implode (lit "display_to_str_tree_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "display_to_str_tree"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "display_to_str_tree_list"))

/- HOL4: display_to_str_tree_v =
  Recclosure (merge_env explorerProg_env_7 (merge_env decProg_env_4 init_env))
    [(«display_to_str_tree»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Item»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Sexp» (Short «Trees»)))
            [Con (SOME (Short «::»))
               [Con (SOME (Long «Sexp» (Short «Str»))) [Var (Short «v2»)];
                App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v1»)]]]);
         (Pcon (SOME (Short «String_1»)) [Pvar «v4»],Con (SOME (Long «Sexp» (Short «Str»))) [Var (Short «v4»)]);
         (Pcon (SOME (Short «Tuple»)) [Pvar «v5»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)])
            (Con (SOME (Long «Sexp» (Short «Str»))) [Lit (StrLit «()»)])
            (Con (SOME (Long «Sexp» (Short «Trees»)))
               [App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v5»)]]));
         (Pcon (SOME (Short «List_1»)) [Pvar «v7»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v7»)])
            (Con (SOME (Long «Sexp» (Short «Str»))) [Lit (StrLit «()»)])
            (Con (SOME (Long «Sexp» (Short «Trees»)))
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v6» (Con (SOME (Long «Sexp» (Short «Grabline»))) [Var (Short «v6»)])];
                   App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v7»)]]]))]);
     («display_to_str_tree_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «display_to_str_tree»); Var (Short «v2»)];
             App Opapp [Var (Short «display_to_str_tree_list»); Var (Short «v1»)]])])] «display_to_str_tree» -/
def display_to_str_tree_v : v :=
  Recclosure (merge_env explorerProg_env_7 (merge_env decProg_env_4 init_env))
    [(implode (lit "display_to_str_tree"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Item"))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                          Ident («namespace».Short (implode (lit "v1")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "String_1")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                [Ident («namespace».Short (implode (lit "v4")))]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tuple")))) [ast.Pvar (implode (lit "v5"))],
              ast.If
                (ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                  [ast.Lit (StrLit (implode (lit "()")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                        Ident («namespace».Short (implode (lit "v5")))]])),
            (ast.Pcon (some («namespace».Short (implode (lit "List_1")))) [ast.Pvar (implode (lit "v7"))],
              ast.If
                (ast.App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v7")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Str")))))
                  [ast.Lit (StrLit (implode (lit "()")))])
                (ast.Con (some («namespace».Long (implode (lit "Sexp")) («namespace».Short (implode (lit "Trees")))))
                  [ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            ast.Fun (implode (lit "v6"))
                              (ast.Con
                                (some
                                  («namespace».Long (implode (lit "Sexp"))
                                    («namespace».Short (implode (lit "Grabline")))))
                                [Ident («namespace».Short (implode (lit "v6")))])],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                            Ident («namespace».Short (implode (lit "v7")))]]]))]),
      (implode (lit "display_to_str_tree_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "display_to_str_tree"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "display_to_str_tree_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "display_to_str_tree"))

/- HOL4: explorerProg_env_8 =
  write «display_to_str_tree» display_to_str_tree_v
    (write «display_to_str_tree_list» display_to_str_tree_list_v explorerProg_env_7) -/
def explorerProg_env_8 : sem_env v :=
  write (implode (lit "display_to_str_tree")) display_to_str_tree_v
    (write (implode (lit "display_to_str_tree_list")) display_to_str_tree_list_v explorerProg_env_7)

/- HOL4: num_to_hex_v =
  Recclosure (merge_env explorerProg_env_8 (merge_env decProg_env_4 init_env))
    [(«num_to_hex»,«v1»,
      App ListAppend
        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Con (SOME (Short «[]»)) [])
           (App Opapp [Var (Short «num_to_hex»); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 16)]]);
         App Opapp
           [Var (Short «num_to_hex_digit»); App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 16)]]])]
    «num_to_hex» -/
def num_to_hex_v : v :=
  Recclosure (merge_env explorerProg_env_8 (merge_env decProg_env_4 init_env))
    [(implode (lit "num_to_hex"), implode (lit "v1"),
        ast.App ListAppend
          [ast.If
              (ast.App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 16))])
              (ast.Con (some («namespace».Short (implode (lit "[]")))) [])
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "num_to_hex"))),
                  ast.App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 16))]]),
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "num_to_hex_digit"))),
                ast.App (Arith (ast.Mod RoundDown) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 16))]]])]
    (implode (lit "num_to_hex"))

/- HOL4: explorerProg_env_9 = write «num_to_hex» num_to_hex_v explorerProg_env_8 -/
def explorerProg_env_9 : sem_env v := write (implode (lit "num_to_hex")) num_to_hex_v explorerProg_env_8

/- HOL4: empty_item_v =
  Closure (merge_env explorerProg_env_9 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»)) [Var (Short «v1»)]) -/
def empty_item_v : v :=
  Closure (merge_env explorerProg_env_9 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1")))) [Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: explorerProg_env_10 = write «empty_item» empty_item_v explorerProg_env_9 -/
def explorerProg_env_10 : sem_env v := write (implode (lit "empty_item")) empty_item_v explorerProg_env_9

/- HOL4: num_to_hex_mlstring_v =
  Closure (merge_env explorerProg_env_10 (merge_env decProg_env_4 init_env)) «v1»
    (App Implode
       [App ListAppend
          [Con (SOME (Short «::»))
             [Lit (Char #"0"); Con (SOME (Short «::»)) [Lit (Char #"x"); Con (SOME (Short «[]»)) []]];
           App Opapp [Var (Short «num_to_hex»); Var (Short «v1»)]]]) -/
def num_to_hex_mlstring_v : v :=
  Closure (merge_env explorerProg_env_10 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Implode
      [ast.App ListAppend
          [ast.Con (some («namespace».Short (implode (lit "::"))))
              [ast.Lit (ast.Char (CHR 48)),
                ast.Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Lit (ast.Char (CHR 120)), ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "num_to_hex"))),
                Ident («namespace».Short (implode (lit "v1")))]]])

/- HOL4: explorerProg_env_11 = write «num_to_hex_mlstring» num_to_hex_mlstring_v explorerProg_env_10 -/
def explorerProg_env_11 : sem_env v :=
  write (implode (lit "num_to_hex_mlstring")) num_to_hex_mlstring_v explorerProg_env_10

/- HOL4: word_to_display_v =
  Closure (merge_env explorerProg_env_11 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp [Var (Short «empty_item»); App Opapp [Var (Short «num_to_hex_mlstring»); Var (Short «v1»)]]) -/
def word_to_display_v : v :=
  Closure (merge_env explorerProg_env_11 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [Ident («namespace».Short (implode (lit "empty_item"))),
        ast.App Opapp
          [Ident («namespace».Short (implode (lit "num_to_hex_mlstring"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: explorerProg_env_12 = write «word_to_display» word_to_display_v explorerProg_env_11 -/
def explorerProg_env_12 : sem_env v :=
  write (implode (lit "word_to_display")) word_to_display_v explorerProg_env_11

/- HOL4: map_to_append_v =
  Recclosure (merge_env explorerProg_env_12 (merge_env decProg_env_4 init_env))
    [(«map_to_append»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «Append»))
               [Con (SOME (Short «List»)) [App Opapp [Var (Short «v3»); Var (Short «v2»)]];
                App Opapp [App Opapp [Var (Short «map_to_append»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «map_to_append» -/
def map_to_append_v : v :=
  Recclosure (merge_env explorerProg_env_12 (merge_env decProg_env_4 init_env))
    [(implode (lit "map_to_append"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                ast.Con (some («namespace».Short (implode (lit "Nil")))) []),
              (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                  [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                ast.Con (some («namespace».Short (implode (lit "Append"))))
                  [ast.Con (some («namespace».Short (implode (lit "List"))))
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v2")))]],
                    ast.App Opapp
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "map_to_append"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "map_to_append"))

/- HOL4: explorerProg_env_13 = write «map_to_append» map_to_append_v explorerProg_env_12 -/
def explorerProg_env_13 : sem_env v :=
  write (implode (lit "map_to_append")) map_to_append_v explorerProg_env_12

/- HOL4: string_imp_v =
  Closure (merge_env explorerProg_env_13 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»)) [Var (Short «v1»)]) -/
def string_imp_v : v :=
  Closure (merge_env explorerProg_env_13 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1")))) [Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: explorerProg_env_14 = write «string_imp» string_imp_v explorerProg_env_13 -/
def explorerProg_env_14 : sem_env v := write (implode (lit "string_imp")) string_imp_v explorerProg_env_13

/- HOL4: lit_to_display_v =
  Closure (merge_env explorerProg_env_14 (merge_env decProg_env_4 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «IntLit»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «empty_item»); App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v2»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Char»);
            Con (SOME (Short «::»))
              [App Opapp
                 [Var (Short «empty_item»);
                  App Implode
                    [App ListAppend
                       [App ListAppend
                          [Con (SOME (Short «::»))
                             [Lit (Char #"#"); Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]];
                           Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
                        Con (SOME (Short «::»)) [Lit (Char #"\""); Con (SOME (Short «[]»)) []]]]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v3»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «StrLit»);
            Con (SOME (Short «::»)) [App Opapp [Var (Short «string_imp»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v4»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Word8»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W8) IntT) [Var (Short «v4»)]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v5»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Word64»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W64) IntT) [Var (Short «v5»)]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v6»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Float64»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W64) IntT) [Var (Short «v6»)]];
               Con (SOME (Short «[]»)) []]])]) -/
def lit_to_display_v : v :=
  Closure (merge_env explorerProg_env_14 (merge_env decProg_env_4 init_env)) (implode (lit "v7"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
            [ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "IntLit"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "empty_item"))),
                      ast.App Opapp
                        [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                          Ident («namespace».Short (implode (lit "v1")))]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
            [ast.Pvar (implode (lit "v2"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Char"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "empty_item"))),
                      ast.App Implode
                        [ast.App ListAppend
                            [ast.App ListAppend
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (ast.Char (CHR 35)),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (ast.Char (CHR 34)),
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (ast.Char (CHR 34)),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
            [ast.Pvar (implode (lit "v3"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "StrLit"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "string_imp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
            [ast.Pvar (implode (lit "v4"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Word8"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_display"))),
                      ast.App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v4")))]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
            [ast.Pvar (implode (lit "v5"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Word64"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_display"))),
                      ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v5")))]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
            [ast.Pvar (implode (lit "v6"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Float64"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_display"))),
                      ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v6")))]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: explorerProg_env_15 = write «lit_to_display» lit_to_display_v explorerProg_env_14 -/
def explorerProg_env_15 : sem_env v :=
  write (implode (lit "lit_to_display")) lit_to_display_v explorerProg_env_14

/- HOL4: id_to_display_v =
  Recclosure (merge_env explorerProg_env_15 (merge_env decProg_env_4 init_env))
    [(«id_to_display»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Short»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Long»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «id_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]])])]
    «id_to_display» -/
def id_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_15 (merge_env decProg_env_4 init_env))
    [(implode (lit "id_to_display"), implode (lit "v4"),
        ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Short"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Long"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "id_to_display"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "id_to_display"))

/- HOL4: explorerProg_env_16 = write «id_to_display» id_to_display_v explorerProg_env_15 -/
def explorerProg_env_16 : sem_env v :=
  write (implode (lit "id_to_display")) id_to_display_v explorerProg_env_15

/- HOL4: ast_t_to_display_list_v =
  Recclosure (merge_env explorerProg_env_16 (merge_env decProg_env_4 init_env))
    [(«ast_t_to_display»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Atvar»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Atfun»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Attup»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v4»)]];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Attup»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v6»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]])]);
     («ast_t_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v1»)]])])] «ast_t_to_display_list» -/
def ast_t_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_16 (merge_env decProg_env_4 init_env))
    [(implode (lit "ast_t_to_display"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Atvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Atfun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Attup"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v4")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Attup"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v6")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "id_to_display"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
      (implode (lit "ast_t_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "ast_t_to_display_list"))

/- HOL4: ast_t_to_display_v =
  Recclosure (merge_env explorerProg_env_16 (merge_env decProg_env_4 init_env))
    [(«ast_t_to_display»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Atvar»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Atfun»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Attup»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v4»)]];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Attup»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v6»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]])]);
     («ast_t_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «ast_t_to_display_list»); Var (Short «v1»)]])])] «ast_t_to_display» -/
def ast_t_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_16 (merge_env decProg_env_4 init_env))
    [(implode (lit "ast_t_to_display"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Atvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Atfun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Attup"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v4")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Attup"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v6")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "id_to_display"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
      (implode (lit "ast_t_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "ast_t_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "ast_t_to_display"))

/- HOL4: explorerProg_env_17 =
  write «ast_t_to_display» ast_t_to_display_v
    (write «ast_t_to_display_list» ast_t_to_display_list_v explorerProg_env_16) -/
def explorerProg_env_17 : sem_env v :=
  write (implode (lit "ast_t_to_display")) ast_t_to_display_v
    (write (implode (lit "ast_t_to_display_list")) ast_t_to_display_list_v explorerProg_env_16)

/- HOL4: pat_to_display_list_v =
  Recclosure (merge_env explorerProg_env_17 (merge_env decProg_env_4 init_env))
    [(«pat_to_display»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
          Con (SOME (Short «Item»)) [Con (SOME (Short «None»)) []; Lit (StrLit «Pany»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pvar»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Plit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pcon»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_to_display_list»); Var (Short «v4»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pref»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pas»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v8»)];
                Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ptannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]])]);
     («pat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «pat_to_display_list»); Var (Short «v1»)]])])] «pat_to_display_list» -/
def pat_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_17 (merge_env decProg_env_4 init_env))
    [(implode (lit "pat_to_display"), implode (lit "v11"),
        ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pany"))),
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Plit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pcon"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v3"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pref"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pas"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Ptannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
      (implode (lit "pat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "pat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pat_to_display_list"))

/- HOL4: pat_to_display_v =
  Recclosure (merge_env explorerProg_env_17 (merge_env decProg_env_4 init_env))
    [(«pat_to_display»,«v11»,
      Mat (Var (Short «v11»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],
          Con (SOME (Short «Item»)) [Con (SOME (Short «None»)) []; Lit (StrLit «Pany»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pvar»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Plit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pcon»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_to_display_list»); Var (Short «v4»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pref»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pas»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v8»)];
                Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ptannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]])]);
     («pat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «pat_to_display_list»); Var (Short «v1»)]])])] «pat_to_display» -/
def pat_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_17 (merge_env decProg_env_4 init_env))
    [(implode (lit "pat_to_display"), implode (lit "v11"),
        ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pany"))),
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Plit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pcon"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v3"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pref"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pas"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [Ident («namespace».Short (implode (lit "v7")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Ptannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
      (implode (lit "pat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "pat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pat_to_display"))

/- HOL4: explorerProg_env_18 =
  write «pat_to_display» pat_to_display_v (write «pat_to_display_list» pat_to_display_list_v explorerProg_env_17) -/
def explorerProg_env_18 : sem_env v :=
  write (implode (lit "pat_to_display")) pat_to_display_v
    (write (implode (lit "pat_to_display_list")) pat_to_display_list_v explorerProg_env_17)

/- HOL4: div_round_to_display_v =
  Closure (merge_env explorerProg_env_18 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Towardszero»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «TowardsZero»)]);
        (Pcon (SOME (Long «Ast» (Short «Rounddown»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «RoundDown»)])]) -/
def div_round_to_display_v : v :=
  Closure (merge_env explorerProg_env_18 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Towardszero"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "TowardsZero")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Rounddown"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "RoundDown")))])])

/- HOL4: explorerProg_env_19 = write «div_round_to_display» div_round_to_display_v explorerProg_env_18 -/
def explorerProg_env_19 : sem_env v :=
  write (implode (lit "div_round_to_display")) div_round_to_display_v explorerProg_env_18

/- HOL4: shift_to_display_v =
  Closure (merge_env explorerProg_env_19 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Lsl»)]);
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Lsr»)]);
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Asr»)]);
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Ror»)])]) -/
def shift_to_display_v : v :=
  Closure (merge_env explorerProg_env_19 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Lsl")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Lsr")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Asr")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Ror")))])])

/- HOL4: explorerProg_env_20 = write «shift_to_display» shift_to_display_v explorerProg_env_19 -/
def explorerProg_env_20 : sem_env v :=
  write (implode (lit "shift_to_display")) shift_to_display_v explorerProg_env_19

/- HOL4: arith_to_display_v =
  Closure (merge_env explorerProg_env_20 (merge_env decProg_env_4 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Long «Ast» (Short «Add»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Add»)]);
        (Pcon (SOME (Long «Ast» (Short «Sub»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Sub»)]);
        (Pcon (SOME (Long «Ast» (Short «Mul»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Mul»)]);
        (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Div»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «div_round_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v2»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Mod»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «div_round_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Neg»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Neg»)]);
        (Pcon (SOME (Long «Ast» (Short «And»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «And»)]);
        (Pcon (SOME (Long «Ast» (Short «Xor»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Xor»)]);
        (Pcon (SOME (Long «Ast» (Short «Or»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Or»)]);
        (Pcon (SOME (Long «Ast» (Short «Not»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Not»)]);
        (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Absolute»)]);
        (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Sqrt»)]);
        (Pcon (SOME (Long «Ast» (Short «Fma»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FMA»)]);
        (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v3»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Shift»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «shift_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]])]) -/
def arith_to_display_v : v :=
  Closure (merge_env explorerProg_env_20 (merge_env decProg_env_4 init_env)) (implode (lit "v4"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Add")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Sub")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Mul")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
            [ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Div"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "div_round_to_display"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
            [ast.Pvar (implode (lit "v2"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Mod"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "div_round_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Neg")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "And")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Xor")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Or")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Not")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Absolute")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Sqrt")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FMA")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
            [ast.Pvar (implode (lit "v3"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Shift"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "shift_to_display"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: explorerProg_env_21 = write «arith_to_display» arith_to_display_v explorerProg_env_20 -/
def explorerProg_env_21 : sem_env v :=
  write (implode (lit "arith_to_display")) arith_to_display_v explorerProg_env_20

/- HOL4: prim_type_to_display_v =
  Closure (merge_env explorerProg_env_21 (merge_env decProg_env_4 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «BoolT»)]);
        (Pcon (SOME (Long «Ast» (Short «Intt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «IntT»)]);
        (Pcon (SOME (Long «Ast» (Short «Chart»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «CharT»)]);
        (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «StrT»)]);
        (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v1»],
         Mat (Var (Short «v1»))
           [(Pcon (SOME (Long «Ast» (Short «W8»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «WordT_W8»)]);
            (Pcon (SOME (Long «Ast» (Short «W64»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «WordT_W64»)])]);
        (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Float64T»)])]) -/
def prim_type_to_display_v : v :=
  Closure (merge_env explorerProg_env_21 (merge_env decProg_env_4 init_env)) (implode (lit "v2"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "BoolT")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "IntT")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CharT")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "StrT")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
            [ast.Pvar (implode (lit "v1"))],
          ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
            [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                ast.App Opapp
                  [Ident («namespace».Short (implode (lit "empty_item"))),
                    ast.Lit (StrLit (implode (lit "WordT_W8")))]),
              (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
                ast.App Opapp
                  [Ident («namespace».Short (implode (lit "empty_item"))),
                    ast.Lit (StrLit (implode (lit "WordT_W64")))])]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Float64T")))])])

/- HOL4: explorerProg_env_22 = write «prim_type_to_display» prim_type_to_display_v explorerProg_env_21 -/
def explorerProg_env_22 : sem_env v :=
  write (implode (lit "prim_type_to_display")) prim_type_to_display_v explorerProg_env_21

/- HOL4: opb_to_display_v =
  Closure (merge_env explorerProg_env_22 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Lt»)]);
        (Pcon (SOME (Long «Ast» (Short «Gt»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Gt»)]);
        (Pcon (SOME (Long «Ast» (Short «Leq»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Leq»)]);
        (Pcon (SOME (Long «Ast» (Short «Geq»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Geq»)])]) -/
def opb_to_display_v : v :=
  Closure (merge_env explorerProg_env_22 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Lt")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Gt"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Gt")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Leq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Geq")))])])

/- HOL4: explorerProg_env_23 = write «opb_to_display» opb_to_display_v explorerProg_env_22 -/
def explorerProg_env_23 : sem_env v :=
  write (implode (lit "opb_to_display")) opb_to_display_v explorerProg_env_22

/- HOL4: test_to_display_v =
  Closure (merge_env explorerProg_env_23 (merge_env decProg_env_4 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Long «Ast» (Short «Equal_1»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Equal»)]);
        (Pcon (SOME (Long «Ast» (Short «Compare»))) [Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Compare»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «opb_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Altcompare»))) [Pvar «v2»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «AltCompare»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «opb_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]])]) -/
def test_to_display_v : v :=
  Closure (merge_env explorerProg_env_23 (merge_env decProg_env_4 init_env)) (implode (lit "v3"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equal_1"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Equal")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
            [ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Compare"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "opb_to_display"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Altcompare")))))
            [ast.Pvar (implode (lit "v2"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
              ast.Lit (StrLit (implode (lit "AltCompare"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "opb_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: explorerProg_env_24 = write «test_to_display» test_to_display_v explorerProg_env_23 -/
def explorerProg_env_24 : sem_env v :=
  write (implode (lit "test_to_display")) test_to_display_v explorerProg_env_23

/- HOL4: thunk_mode_to_display_v =
  Closure (merge_env explorerProg_env_24 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Evaluated»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Evaluated»)]);
        (Pcon (SOME (Long «Ast» (Short «Notevaluated»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «NotEvaluated»)])]) -/
def thunk_mode_to_display_v : v :=
  Closure (merge_env explorerProg_env_24 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Evaluated"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Evaluated")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Notevaluated"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "NotEvaluated")))])])

/- HOL4: explorerProg_env_25 = write «thunk_mode_to_display» thunk_mode_to_display_v explorerProg_env_24 -/
def explorerProg_env_25 : sem_env v :=
  write (implode (lit "thunk_mode_to_display")) thunk_mode_to_display_v explorerProg_env_24

/- HOL4: thunk_op_to_display_v =
  Closure (merge_env explorerProg_env_25 (merge_env decProg_env_4 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Long «Ast» (Short «Allocthunk»))) [Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «AllocThunk»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «thunk_mode_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Updatethunk»))) [Pvar «v2»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «UpdateThunk»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «thunk_mode_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Forcethunk»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «ForceThunk»)])]) -/
def thunk_op_to_display_v : v :=
  Closure (merge_env explorerProg_env_25 (merge_env decProg_env_4 init_env)) (implode (lit "v3"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Allocthunk")))))
            [ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
              ast.Lit (StrLit (implode (lit "AllocThunk"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "thunk_mode_to_display"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Updatethunk")))))
            [ast.Pvar (implode (lit "v2"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
              ast.Lit (StrLit (implode (lit "UpdateThunk"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "thunk_mode_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "ForceThunk")))])])

/- HOL4: explorerProg_env_26 = write «thunk_op_to_display» thunk_op_to_display_v explorerProg_env_25 -/
def explorerProg_env_26 : sem_env v :=
  write (implode (lit "thunk_op_to_display")) thunk_op_to_display_v explorerProg_env_25

/- HOL4: op_to_display_v =
  Closure (merge_env explorerProg_env_26 (merge_env decProg_env_4 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Long «Ast» (Short «Arith»))) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Arith»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «arith_to_display»); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «prim_type_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindexarith»))) [Pvar «v3»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «UnsafeIndexArith»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «arith_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindextest»))) [Pvar «v4»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «UnsafeIndexTest»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «test_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Long «Ast» (Short «Fromto»))) [Pvar «v6»; Pvar «v5»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «FromTo»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «prim_type_to_display»); Var (Short «v6»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «prim_type_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Long «Ast» (Short «Equality»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Equality»)]);
        (Pcon (SOME (Long «Ast» (Short «Polycompare»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «PolyCompare»)]);
        (Pcon (SOME (Long «Ast» (Short «Ptreq»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «PtrEq»)]);
        (Pcon (SOME (Long «Ast» (Short «Test»))) [Pvar «v8»; Pvar «v7»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Test»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «test_to_display»); Var (Short «v8»)];
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «prim_type_to_display»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Long «Ast» (Short «Opapp»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Opapp»)]);
        (Pcon (SOME (Long «Ast» (Short «Opassign»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Opassign»)]);
        (Pcon (SOME (Long «Ast» (Short «Opref»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Opref»)]);
        (Pcon (SOME (Long «Ast» (Short «Opderef»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Opderef»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8alloc»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8alloc»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8sub»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8length»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8length»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scaneq»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8ScanEq»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scanneq»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8ScanNeq»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8update»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8subBit»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8updateBit»)]);
        (Pcon (SOME (Long «Ast» (Short «Copystrstr»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyStrStr»)]);
        (Pcon (SOME (Long «Ast» (Short «Copystraw8»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyStrAw8»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8str»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyAw8Str»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8aw8»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyAw8Aw8»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecvec»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyVecVec»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecarr»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyVecArr»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrvec»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyArrVec»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrarr»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «CopyArrArr»)]);
        (Pcon (SOME (Long «Ast» (Short «Xoraw8str_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «XorAw8Str_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Implode»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Implode»)]);
        (Pcon (SOME (Long «Ast» (Short «Explode»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Explode»)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Strsub»)]);
        (Pcon (SOME (Long «Ast» (Short «Strlen»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Strlen»)]);
        (Pcon (SOME (Long «Ast» (Short «Strscaneq»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «StrScanEq»)]);
        (Pcon (SOME (Long «Ast» (Short «Strscanneq»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «StrScanNeq»)]);
        (Pcon (SOME (Long «Ast» (Short «Strcat»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Strcat»)]);
        (Pcon (SOME (Long «Ast» (Short «Vfromlist»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «VfromList»)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Vsub»)]);
        (Pcon (SOME (Long «Ast» (Short «Vlength»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Vlength»)]);
        (Pcon (SOME (Long «Ast» (Short «Aalloc»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aalloc»)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocempty»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «AallocEmpty»)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocfixed»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «AallocFixed»)]);
        (Pcon (SOME (Long «Ast» (Short «Asub»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Asub»)]);
        (Pcon (SOME (Long «Ast» (Short «Alength»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Alength»)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Aupdate»)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Strsub_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Vsub_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Asub_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Asub_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aupdate_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8sub_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8update_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8subBit_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit_unsafe»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «Aw8updateBit_unsafe»)]);
        (Pcon (SOME (Long «Ast» (Short «Thunkop»))) [Pvar «v9»],
         App Opapp [Var (Short «thunk_op_to_display»); Var (Short «v9»)]);
        (Pcon (SOME (Long «Ast» (Short «Listappend»))) [],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «ListAppend»)]);
        (Pcon (SOME (Long «Ast» (Short «Configgc»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «ConfigGC»)]);
        (Pcon (SOME (Long «Ast» (Short «Ffi»))) [Pvar «v10»],
         App Opapp [Var (Short «empty_item»); Lit (StrLit «FFI v35»)]);
        (Pcon (SOME (Long «Ast» (Short «Eval»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Eval»)]);
        (Pcon (SOME (Long «Ast» (Short «Env_id»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Env_id»)])]) -/
def op_to_display_v : v :=
  Closure (merge_env explorerProg_env_26 (merge_env decProg_env_4 init_env)) (implode (lit "v11"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Arith"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "arith_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "prim_type_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
            [ast.Pvar (implode (lit "v3"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
              ast.Lit (StrLit (implode (lit "UnsafeIndexArith"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "arith_to_display"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
            [ast.Pvar (implode (lit "v4"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
              ast.Lit (StrLit (implode (lit "UnsafeIndexTest"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "test_to_display"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
            [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "FromTo"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "prim_type_to_display"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "prim_type_to_display"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Equality")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "PolyCompare")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "PtrEq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
            [ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Test"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "test_to_display"))),
                      Ident («namespace».Short (implode (lit "v8")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "prim_type_to_display"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Opapp")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Opassign")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Opref")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Opderef")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8alloc")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8sub")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8length")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8ScanEq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8ScanNeq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8update")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8subBit")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8updateBit")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyStrStr")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyStrAw8")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyAw8Str")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyAw8Aw8")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyVecVec")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyVecArr")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyArrVec")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "CopyArrArr")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "XorAw8Str_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Implode")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Explode")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Strsub")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Strlen")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "StrScanEq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "StrScanNeq")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Strcat")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "VfromList")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Vsub")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Vlength")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aalloc")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "AallocEmpty")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "AallocFixed")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Asub")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Alength")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aupdate")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Strsub_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Vsub_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Asub_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "Aupdate_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Aw8sub_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "Aw8update_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "Aw8subBit_unsafe")))]),
        (ast.Pcon
            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
            [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "Aw8updateBit_unsafe")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
            [ast.Pvar (implode (lit "v9"))],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "thunk_op_to_display"))),
              Ident («namespace».Short (implode (lit "v9")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "ListAppend")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "ConfigGC")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
            [ast.Pvar (implode (lit "v10"))],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FFI v35")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Eval")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Env_id")))])])

/- HOL4: explorerProg_env_27 = write «op_to_display» op_to_display_v explorerProg_env_26 -/
def explorerProg_env_27 : sem_env v :=
  write (implode (lit "op_to_display")) op_to_display_v explorerProg_env_26

/- HOL4: lop_to_display_v =
  Closure (merge_env explorerProg_env_27 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Andalso»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Andalso»)]);
        (Pcon (SOME (Long «Ast» (Short «Orelse»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Orelse»)])]) -/
def lop_to_display_v : v :=
  Closure (merge_env explorerProg_env_27 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Andalso")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Orelse")))])])

/- HOL4: explorerProg_env_28 = write «lop_to_display» lop_to_display_v explorerProg_env_27 -/
def explorerProg_env_28 : sem_env v :=
  write (implode (lit "lop_to_display")) lop_to_display_v explorerProg_env_27

/- HOL4: exp_to_display_list_v =
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(«exp_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v2»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Con»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «exp_to_display_list»); Var (Short «v6»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ident»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «id_to_display»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Fun»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «App»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «op_to_display»); Var (Short «v12»)];
                App Opapp [Var (Short «exp_to_display_list»); Var (Short «v11»)]]]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Log»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lop_to_display»); Var (Short «v15»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v14»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «If»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v18»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v17»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v20»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v19»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v24»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v23»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v26»; Pvar «v25»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Letrec»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_to_display_list»); Var (Short «v26»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Tannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v30»; Pvar «v29»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v30»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Open»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v31» (Con (SOME (Short «String_1»)) [Var (Short «v31»)])];
                      Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v32»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Assert»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v35»)]; Con (SOME (Short «[]»)) []]])]);
     («exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «exp_to_display_list»); Var (Short «v1»)]])]);
     («pat_exp_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v3»)]])])]);
     («fun_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [Con (SOME (Short «String_1»)) [Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «String_1»)) [Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_to_display_list»); Var (Short «v5»)]])])])])] «exp_to_display_list» -/
def exp_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(implode (lit "exp_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Lit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v5"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Ident"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "id_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Fun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "App"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "op_to_display"))),
                          Ident («namespace».Short (implode (lit "v12")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v11")))]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Log"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lop_to_display"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v14")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "If"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v16")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v19")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v21"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v21")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v23")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Letrec"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v26")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v25")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Tannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Lannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v30")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Open"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v31"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v31")))])],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Assert"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "exp_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_exp_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                            [Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "exp_to_display_list"))

/- HOL4: exp_to_display_v =
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(«exp_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v2»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Con»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «exp_to_display_list»); Var (Short «v6»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ident»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «id_to_display»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Fun»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «App»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «op_to_display»); Var (Short «v12»)];
                App Opapp [Var (Short «exp_to_display_list»); Var (Short «v11»)]]]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Log»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lop_to_display»); Var (Short «v15»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v14»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «If»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v18»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v17»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v20»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v19»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v24»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v23»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v26»; Pvar «v25»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Letrec»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_to_display_list»); Var (Short «v26»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Tannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v30»; Pvar «v29»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v30»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Open»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v31» (Con (SOME (Short «String_1»)) [Var (Short «v31»)])];
                      Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v32»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Assert»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v35»)]; Con (SOME (Short «[]»)) []]])]);
     («exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «exp_to_display_list»); Var (Short «v1»)]])]);
     («pat_exp_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v3»)]])])]);
     («fun_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [Con (SOME (Short «String_1»)) [Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «String_1»)) [Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_to_display_list»); Var (Short «v5»)]])])])])] «exp_to_display» -/
def exp_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(implode (lit "exp_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Lit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v5"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Ident"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "id_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Fun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "App"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "op_to_display"))),
                          Ident («namespace».Short (implode (lit "v12")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v11")))]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Log"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lop_to_display"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v14")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "If"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v16")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v19")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v21"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v21")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v23")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Letrec"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v26")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v25")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Tannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Lannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v30")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Open"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v31"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v31")))])],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Assert"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "exp_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_exp_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                            [Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "exp_to_display"))

/- HOL4: fun_to_display_list_v =
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(«exp_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v2»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Con»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «exp_to_display_list»); Var (Short «v6»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ident»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «id_to_display»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Fun»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «App»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «op_to_display»); Var (Short «v12»)];
                App Opapp [Var (Short «exp_to_display_list»); Var (Short «v11»)]]]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Log»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lop_to_display»); Var (Short «v15»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v14»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «If»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v18»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v17»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v20»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v19»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v24»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v23»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v26»; Pvar «v25»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Letrec»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_to_display_list»); Var (Short «v26»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Tannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v30»; Pvar «v29»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v30»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Open»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v31» (Con (SOME (Short «String_1»)) [Var (Short «v31»)])];
                      Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v32»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Assert»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v35»)]; Con (SOME (Short «[]»)) []]])]);
     («exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «exp_to_display_list»); Var (Short «v1»)]])]);
     («pat_exp_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v3»)]])])]);
     («fun_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [Con (SOME (Short «String_1»)) [Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «String_1»)) [Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_to_display_list»); Var (Short «v5»)]])])])])] «fun_to_display_list» -/
def fun_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(implode (lit "exp_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Lit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v5"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Ident"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "id_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Fun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "App"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "op_to_display"))),
                          Ident («namespace».Short (implode (lit "v12")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v11")))]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Log"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lop_to_display"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v14")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "If"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v16")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v19")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v21"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v21")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v23")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Letrec"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v26")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v25")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Tannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Lannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v30")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Open"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v31"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v31")))])],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Assert"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "exp_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_exp_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                            [Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "fun_to_display_list"))

/- HOL4: pat_exp_to_display_list_v =
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(«exp_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v3»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v2»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Con»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «id_to_display»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «exp_to_display_list»); Var (Short «v6»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Ident»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «id_to_display»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Fun»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v10»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «App»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «op_to_display»); Var (Short «v12»)];
                App Opapp [Var (Short «exp_to_display_list»); Var (Short «v11»)]]]);
         (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Log»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lop_to_display»); Var (Short «v15»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v14»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «If»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v18»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v17»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v20»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v19»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v24»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Var (Short «v21»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v23»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «exp_to_display»); Var (Short «v22»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v26»; Pvar «v25»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Letrec»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_to_display_list»); Var (Short «v26»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Tannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v30»; Pvar «v29»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Lannot»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v30»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Open»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v31» (Con (SOME (Short «String_1»)) [Var (Short «v31»)])];
                      Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v32»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Assert»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «exp_to_display»); Var (Short «v35»)]; Con (SOME (Short «[]»)) []]])]);
     («exp_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «exp_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «exp_to_display_list»); Var (Short «v1»)]])]);
     («pat_exp_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_exp_to_display_list»); Var (Short «v3»)]])])]);
     («fun_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [Con (SOME (Short «String_1»)) [Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «String_1»)) [Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_to_display_list»); Var (Short «v5»)]])])])])] «pat_exp_to_display_list» -/
def pat_exp_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_28 (merge_env decProg_env_4 init_env))
    [(implode (lit "exp_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Lit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v5"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "id_to_display"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                [ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Ident"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "id_to_display"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Fun"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v10")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "App"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "op_to_display"))),
                          Ident («namespace».Short (implode (lit "v12")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v11")))]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Log"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lop_to_display"))),
                          Ident («namespace».Short (implode (lit "v15")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v14")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "If"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v16")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                [ast.Pvar (implode (lit "v20")), ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v20")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v19")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23")), ast.Pvar (implode (lit "v22"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v24"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v21"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v21")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v23")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Letrec"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v26")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v25")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                [ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Tannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Lannot"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v30")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Open"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v31"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v31")))])],
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Assert"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "exp_to_display"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "exp_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "exp_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_exp_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_exp_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                            [Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "pat_exp_to_display_list"))

/- HOL4: explorerProg_env_29 =
  write «exp_to_display» exp_to_display_v
    (write «exp_to_display_list» exp_to_display_list_v
       (write «pat_exp_to_display_list» pat_exp_to_display_list_v
          (write «fun_to_display_list» fun_to_display_list_v explorerProg_env_28))) -/
def explorerProg_env_29 : sem_env v :=
  write (implode (lit "exp_to_display")) exp_to_display_v
    (write (implode (lit "exp_to_display_list")) exp_to_display_list_v
      (write (implode (lit "pat_exp_to_display_list")) pat_exp_to_display_list_v
        (write (implode (lit "fun_to_display_list")) fun_to_display_list_v explorerProg_env_28)))

/- HOL4: source_to_display_dec_list_v =
  Recclosure (merge_env explorerProg_env_29 (merge_env decProg_env_4 init_env))
    [(«source_to_display_dec»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dlet»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dletrec»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v8»
                     (Mat (Var (Short «v8»))
                        [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                          Mat (Var (Short «v6»))
                            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                              Con (SOME (Short «Tuple»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Short «String_1»)) [Var (Short «v7»)];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «String_1»)) [Var (Short «v5»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v4»)];
                                          Con (SOME (Short «[]»)) []]]]])])])]; Var (Short «v9»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v21»; Pvar «v20»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dtype»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v19»
                     (Mat (Var (Short «v19»))
                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                          Mat (Var (Short «v17»))
                            [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                              Con (SOME (Short «Tuple»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Short «Tuple»))
                                      [App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             Fun «v11» (Con (SOME (Short «String_1»)) [Var (Short «v11»)])];
                                          Var (Short «v18»)]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «String_1»)) [Var (Short «v16»)];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Tuple»))
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Long «List» (Short «map»));
                                                   Fun «v14»
                                                     (Mat (Var (Short «v14»))
                                                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                          Con (SOME (Short «Tuple»))
                                                            [Con (SOME (Short «::»))
                                                               [Con (SOME (Short «String_1»)) [Var (Short «v13»)];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tuple»))
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Long «List» (Short «map»));
                                                                            Var (Short «ast_t_to_display»)];
                                                                         Var (Short «v12»)]];
                                                                   Con (SOME (Short «[]»)) []]]])])]; Var (Short «v15»)]];
                                          Con (SOME (Short «[]»)) []]]]])])])]; Var (Short «v20»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dtabbrev»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v22» (Con (SOME (Short «String_1»)) [Var (Short «v22»)])];
                      Var (Short «v25»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «String_1»)) [Var (Short «v24»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v23»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dexn»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v28»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»))
                     [App Opapp
                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «ast_t_to_display»)]; Var (Short «v27»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v31»; Pvar «v30»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dmod»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v31»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v30»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dlocal»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v32»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Denv»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v34»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v37»; Pvar «v36»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dopen»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v35» (Con (SOME (Short «String_1»)) [Var (Short «v35»)])];
                      Var (Short «v36»)]]; Con (SOME (Short «[]»)) []]])]);
     («source_to_display_dec_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «source_to_display_dec»); Var (Short «v2»)];
             App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v1»)]])])] «source_to_display_dec_list» -/
def source_to_display_dec_list_v : v :=
  Recclosure (merge_env explorerProg_env_29 (merge_env decProg_env_4 init_env))
    [(implode (lit "source_to_display_dec"), implode (lit "v38"),
        ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dlet"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dletrec"))),
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          ast.Fun (implode (lit "v8"))
                            (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(ast.Pcon none [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
                                  ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(ast.Pcon none [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                      [Ident («namespace».Short (implode (lit "v5")))],
                                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]])])])],
                      Ident («namespace».Short (implode (lit "v9")))]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dtype"))),
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          ast.Fun (implode (lit "v19"))
                            (ast.Mat (Ident («namespace».Short (implode (lit "v19"))))
                              [(ast.Pcon none [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17"))],
                                  ast.Mat (Ident («namespace».Short (implode (lit "v17"))))
                                    [(ast.Pcon none [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            ast.Fun (implode (lit "v11"))
                                                              (ast.Con
                                                                (some («namespace».Short (implode (lit "String_1"))))
                                                                [Ident («namespace».Short (implode (lit "v11")))])],
                                                        Ident («namespace».Short (implode (lit "v18")))]],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                      [Ident («namespace».Short (implode (lit "v16")))],
                                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    ast.Fun (implode (lit "v14"))
                                                                      (ast.Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v14"))))
                                                                        [(ast.Pcon none
                                                                              [ast.Pvar (implode (lit "v13")),
                                                                                ast.Pvar (implode (lit "v12"))],
                                                                            ast.Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tuple"))))
                                                                              [ast.Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "String_1"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13")))],
                                                                                    ast.Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tuple"))))
                                                                                          [ast.App Opapp
                                                                                              [ast.App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "List"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "map")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "ast_t_to_display")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v12")))]],
                                                                                        ast.Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]])])],
                                                                Ident («namespace».Short (implode (lit "v15")))]],
                                                        ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]])])])],
                      Ident («namespace».Short (implode (lit "v20")))]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")),
                  ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dtabbrev"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v22"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v22")))])],
                              Ident («namespace».Short (implode (lit "v25")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [Ident («namespace».Short (implode (lit "v24")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                                  Ident («namespace».Short (implode (lit "v23")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dexn"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "ast_t_to_display")))],
                                  Ident («namespace».Short (implode (lit "v27")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [ast.Pvar (implode (lit "v31")), ast.Pvar (implode (lit "v30"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dmod"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v31")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                                  Ident («namespace».Short (implode (lit "v30")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dlocal"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                                  Ident («namespace».Short (implode (lit "v32")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Denv"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dopen"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v35"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v35")))])],
                              Ident («namespace».Short (implode (lit "v36")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "source_to_display_dec_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_display_dec"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "source_to_display_dec_list"))

/- HOL4: source_to_display_dec_v =
  Recclosure (merge_env explorerProg_env_29 (merge_env decProg_env_4 init_env))
    [(«source_to_display_dec»,«v38»,
      Mat (Var (Short «v38»))
        [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dlet»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pat_to_display»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «exp_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v10»; Pvar «v9»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dletrec»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v8»
                     (Mat (Var (Short «v8»))
                        [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                          Mat (Var (Short «v6»))
                            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                              Con (SOME (Short «Tuple»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Short «String_1»)) [Var (Short «v7»)];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «String_1»)) [Var (Short «v5»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «exp_to_display»); Var (Short «v4»)];
                                          Con (SOME (Short «[]»)) []]]]])])])]; Var (Short «v9»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v21»; Pvar «v20»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dtype»);
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v19»
                     (Mat (Var (Short «v19»))
                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                          Mat (Var (Short «v17»))
                            [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                              Con (SOME (Short «Tuple»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Short «Tuple»))
                                      [App Opapp
                                         [App Opapp
                                            [Var (Long «List» (Short «map»));
                                             Fun «v11» (Con (SOME (Short «String_1»)) [Var (Short «v11»)])];
                                          Var (Short «v18»)]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «String_1»)) [Var (Short «v16»)];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Tuple»))
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Long «List» (Short «map»));
                                                   Fun «v14»
                                                     (Mat (Var (Short «v14»))
                                                        [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                          Con (SOME (Short «Tuple»))
                                                            [Con (SOME (Short «::»))
                                                               [Con (SOME (Short «String_1»)) [Var (Short «v13»)];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Short «Tuple»))
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Long «List» (Short «map»));
                                                                            Var (Short «ast_t_to_display»)];
                                                                         Var (Short «v12»)]];
                                                                   Con (SOME (Short «[]»)) []]]])])]; Var (Short «v15»)]];
                                          Con (SOME (Short «[]»)) []]]]])])])]; Var (Short «v20»)]]);
         (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dtabbrev»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v22» (Con (SOME (Short «String_1»)) [Var (Short «v22»)])];
                      Var (Short «v25»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «String_1»)) [Var (Short «v24»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ast_t_to_display»); Var (Short «v23»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dexn»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v28»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»))
                     [App Opapp
                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «ast_t_to_display»)]; Var (Short «v27»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v31»; Pvar «v30»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dmod»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»)) [Var (Short «v31»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v30»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dlocal»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v33»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v32»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Denv»);
             Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v34»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v37»; Pvar «v36»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Dopen»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»))
                  [App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»)); Fun «v35» (Con (SOME (Short «String_1»)) [Var (Short «v35»)])];
                      Var (Short «v36»)]]; Con (SOME (Short «[]»)) []]])]);
     («source_to_display_dec_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «source_to_display_dec»); Var (Short «v2»)];
             App Opapp [Var (Short «source_to_display_dec_list»); Var (Short «v1»)]])])] «source_to_display_dec» -/
def source_to_display_dec_v : v :=
  Recclosure (merge_env explorerProg_env_29 (merge_env decProg_env_4 init_env))
    [(implode (lit "source_to_display_dec"), implode (lit "v38"),
        ast.Mat (Ident («namespace».Short (implode (lit "v38"))))
          [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dlet"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "exp_to_display"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dletrec"))),
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          ast.Fun (implode (lit "v8"))
                            (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(ast.Pcon none [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
                                  ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(ast.Pcon none [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                      [Ident («namespace».Short (implode (lit "v5")))],
                                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.App Opapp
                                                          [Ident («namespace».Short (implode (lit "exp_to_display"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]])])])],
                      Ident («namespace».Short (implode (lit "v9")))]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                [ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dtype"))),
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          ast.Fun (implode (lit "v19"))
                            (ast.Mat (Ident («namespace».Short (implode (lit "v19"))))
                              [(ast.Pcon none [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17"))],
                                  ast.Mat (Ident («namespace».Short (implode (lit "v17"))))
                                    [(ast.Pcon none [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15"))],
                                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            ast.Fun (implode (lit "v11"))
                                                              (ast.Con
                                                                (some («namespace».Short (implode (lit "String_1"))))
                                                                [Ident («namespace».Short (implode (lit "v11")))])],
                                                        Ident («namespace».Short (implode (lit "v18")))]],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                                      [Ident («namespace».Short (implode (lit "v16")))],
                                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    ast.Fun (implode (lit "v14"))
                                                                      (ast.Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v14"))))
                                                                        [(ast.Pcon none
                                                                              [ast.Pvar (implode (lit "v13")),
                                                                                ast.Pvar (implode (lit "v12"))],
                                                                            ast.Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Tuple"))))
                                                                              [ast.Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [ast.Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "String_1"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v13")))],
                                                                                    ast.Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [ast.Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Tuple"))))
                                                                                          [ast.App Opapp
                                                                                              [ast.App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "List"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "map")))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "ast_t_to_display")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v12")))]],
                                                                                        ast.Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]])])],
                                                                Ident («namespace».Short (implode (lit "v15")))]],
                                                        ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]])])])],
                      Ident («namespace».Short (implode (lit "v20")))]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                [ast.Pvar (implode (lit "v26")), ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")),
                  ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dtabbrev"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v22"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v22")))])],
                              Ident («namespace».Short (implode (lit "v25")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                            [Ident («namespace».Short (implode (lit "v24")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "ast_t_to_display"))),
                                  Ident («namespace».Short (implode (lit "v23")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                [ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")), ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dexn"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v28")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "ast_t_to_display")))],
                                  Ident («namespace».Short (implode (lit "v27")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                [ast.Pvar (implode (lit "v31")), ast.Pvar (implode (lit "v30"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dmod"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v31")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                                  Ident («namespace».Short (implode (lit "v30")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "Dlocal"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                              Ident («namespace».Short (implode (lit "v33")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                                  Ident («namespace».Short (implode (lit "v32")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                [ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Denv"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                [ast.Pvar (implode (lit "v37")), ast.Pvar (implode (lit "v36"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Dopen"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  ast.Fun (implode (lit "v35"))
                                    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [Ident («namespace».Short (implode (lit "v35")))])],
                              Ident («namespace».Short (implode (lit "v36")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "source_to_display_dec_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_display_dec"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_display_dec_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "source_to_display_dec"))

/- HOL4: explorerProg_env_30 =
  write «source_to_display_dec» source_to_display_dec_v
    (write «source_to_display_dec_list» source_to_display_dec_list_v explorerProg_env_29) -/
def explorerProg_env_30 : sem_env v :=
  write (implode (lit "source_to_display_dec")) source_to_display_dec_v
    (write (implode (lit "source_to_display_dec_list")) source_to_display_dec_list_v explorerProg_env_29)

/- HOL4: source_to_strs_v =
  Closure (merge_env explorerProg_env_30 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Short «map_to_append»);
           App Opapp
             [App Opapp
                [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
              App Opapp
                [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)]; Var (Short «source_to_display_dec»)]]];
        Var (Short «v1»)]) -/
def source_to_strs_v : v :=
  Closure (merge_env explorerProg_env_30 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident («namespace».Short (implode (lit "map_to_append"))),
            ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "o"))),
                    ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "Sexp"))
                            («namespace».Short (implode (lit "str_tree_to_strings")))),
                        ast.Lit (StrLit (implode (lit "\n\n")))]],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "o"))),
                        Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                    Ident («namespace».Short (implode (lit "source_to_display_dec")))]]],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: explorerProg_env_31 = write «source_to_strs» source_to_strs_v explorerProg_env_30 -/
def explorerProg_env_31 : sem_env v :=
  write (implode (lit "source_to_strs")) source_to_strs_v explorerProg_env_30

/- HOL4: explorerProg_env_32 =
  write_cons «Pref» (1,TypeStamp «Pref» 78 5)
    (write_cons «Pas» (2,TypeStamp «Pas» 78 4)
       (write_cons «Pcon» (2,TypeStamp «Pcon» 78 3)
          (write_cons «Plit» (1,TypeStamp «Plit» 78 2)
             (write_cons «Pvar» (1,TypeStamp «Pvar» 78 1)
                (write_cons «Pany» (0,TypeStamp «Pany» 78 0) explorerProg_env_31))))) -/
def explorerProg_env_32 : sem_env v :=
  write_cons (implode (lit "Pref")) (1, TypeStamp (implode (lit "Pref")) 78 5)
    (write_cons (implode (lit "Pas")) (2, TypeStamp (implode (lit "Pas")) 78 4)
      (write_cons (implode (lit "Pcon")) (2, TypeStamp (implode (lit "Pcon")) 78 3)
        (write_cons (implode (lit "Plit")) (1, TypeStamp (implode (lit "Plit")) 78 2)
          (write_cons (implode (lit "Pvar")) (1, TypeStamp (implode (lit "Pvar")) 78 1)
            (write_cons (implode (lit "Pany")) (0, TypeStamp (implode (lit "Pany")) 78 0) explorerProg_env_31)))))

/- HOL4: explorerProg_env_33 =
  write_cons «Id» (0,TypeStamp «Id» 79 7)
    (write_cons «El» (1,TypeStamp «El» 79 6)
       (write_cons «Leneq» (1,TypeStamp «Leneq» 79 5)
          (write_cons «Tagleneq» (2,TypeStamp «Tagleneq» 79 4)
             (write_cons «Globalvarlookup» (1,TypeStamp «Globalvarlookup» 79 3)
                (write_cons «Globalvarinit» (1,TypeStamp «Globalvarinit» 79 2)
                   (write_cons «Globalvaralloc» (1,TypeStamp «Globalvaralloc» 79 1)
                      (write_cons «Src» (1,TypeStamp «Src» 79 0) explorerProg_env_32))))))) -/
def explorerProg_env_33 : sem_env v :=
  write_cons (implode (lit "Id")) (0, TypeStamp (implode (lit "Id")) 79 7)
    (write_cons (implode (lit "El")) (1, TypeStamp (implode (lit "El")) 79 6)
      (write_cons (implode (lit "Leneq")) (1, TypeStamp (implode (lit "Leneq")) 79 5)
        (write_cons (implode (lit "Tagleneq")) (2, TypeStamp (implode (lit "Tagleneq")) 79 4)
          (write_cons (implode (lit "Globalvarlookup")) (1, TypeStamp (implode (lit "Globalvarlookup")) 79 3)
            (write_cons (implode (lit "Globalvarinit")) (1, TypeStamp (implode (lit "Globalvarinit")) 79 2)
              (write_cons (implode (lit "Globalvaralloc")) (1, TypeStamp (implode (lit "Globalvaralloc")) 79 1)
                (write_cons (implode (lit "Src")) (1, TypeStamp (implode (lit "Src")) 79 0) explorerProg_env_32)))))))

/- HOL4: explorerProg_env_34 =
  write_cons «Tick» (2,TypeStamp «Tick» 80 11)
    (write_cons «Letrec» (3,TypeStamp «Letrec» 80 10)
       (write_cons «Let» (4,TypeStamp «Let» 80 9)
          (write_cons «Mat» (3,TypeStamp «Mat» 80 8)
             (write_cons «If» (4,TypeStamp «If» 80 7)
                (write_cons «App» (3,TypeStamp «App» 80 6)
                   (write_cons «Fun» (3,TypeStamp «Fun» 80 5)
                      (write_cons «Var_local» (2,TypeStamp «Var_local» 80 4)
                         (write_cons «Con» (3,TypeStamp «Con» 80 3)
                            (write_cons «Lit» (2,TypeStamp «Lit» 80 2)
                               (write_cons «Handle» (3,TypeStamp «Handle» 80 1)
                                  (write_cons «Raise» (2,TypeStamp «Raise» 80 0) explorerProg_env_33))))))))))) -/
def explorerProg_env_34 : sem_env v :=
  write_cons (implode (lit "Tick")) (2, TypeStamp (implode (lit "Tick")) 80 11)
    (write_cons (implode (lit "Letrec")) (3, TypeStamp (implode (lit "Letrec")) 80 10)
      (write_cons (implode (lit "Let")) (4, TypeStamp (implode (lit "Let")) 80 9)
        (write_cons (implode (lit "Mat")) (3, TypeStamp (implode (lit "Mat")) 80 8)
          (write_cons (implode (lit "If")) (4, TypeStamp (implode (lit "If")) 80 7)
            (write_cons (implode (lit "App")) (3, TypeStamp (implode (lit "App")) 80 6)
              (write_cons (implode (lit "Fun")) (3, TypeStamp (implode (lit "Fun")) 80 5)
                (write_cons (implode (lit "Var_local")) (2, TypeStamp (implode (lit "Var_local")) 80 4)
                  (write_cons (implode (lit "Con")) (3, TypeStamp (implode (lit "Con")) 80 3)
                    (write_cons (implode (lit "Lit")) (2, TypeStamp (implode (lit "Lit")) 80 2)
                      (write_cons (implode (lit "Handle")) (3, TypeStamp (implode (lit "Handle")) 80 1)
                        (write_cons (implode (lit "Raise")) (2, TypeStamp (implode (lit "Raise")) 80 0)
                          explorerProg_env_33)))))))))))

/- HOL4: num_to_display_v =
  Closure (merge_env explorerProg_env_34 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»)) [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def num_to_display_v : v :=
  Closure (merge_env explorerProg_env_34 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
      [ast.App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: explorerProg_env_35 = write «num_to_display» num_to_display_v explorerProg_env_34 -/
def explorerProg_env_35 : sem_env v :=
  write (implode (lit "num_to_display")) num_to_display_v explorerProg_env_34

/- HOL4: item_with_num_v =
  Closure (merge_env explorerProg_env_35 (merge_env decProg_env_4 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Short «Item»))
          [Con (SOME (Short «None»)) []; Var (Short «v2»);
           Con (SOME (Short «::»))
             [App Opapp [Var (Short «num_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]])) -/
def item_with_num_v : v :=
  Closure (merge_env explorerProg_env_35 (merge_env decProg_env_4 init_env)) (implode (lit "v2"))
    (ast.Fun (implode (lit "v1"))
      (ast.Con (some («namespace».Short (implode (lit "Item"))))
        [ast.Con (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2"))),
          ast.Con (some («namespace».Short (implode (lit "::"))))
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "num_to_display"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: explorerProg_env_36 = write «item_with_num» item_with_num_v explorerProg_env_35 -/
def explorerProg_env_36 : sem_env v :=
  write (implode (lit "item_with_num")) item_with_num_v explorerProg_env_35

/- HOL4: item_with_nums_v =
  Closure (merge_env explorerProg_env_36 (merge_env decProg_env_4 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Item»))
          [Con (SOME (Short «None»)) []; Var (Short «v1»);
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)]; Var (Short «v2»)]])) -/
def item_with_nums_v : v :=
  Closure (merge_env explorerProg_env_36 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Fun (implode (lit "v2"))
      (ast.Con (some («namespace».Short (implode (lit "Item"))))
        [ast.Con (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v1"))),
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "num_to_display")))],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: explorerProg_env_37 = write «item_with_nums» item_with_nums_v explorerProg_env_36 -/
def explorerProg_env_37 : sem_env v :=
  write (implode (lit "item_with_nums")) item_with_nums_v explorerProg_env_36

/- HOL4: opt_con_to_display_v =
  Closure (merge_env explorerProg_env_37 (merge_env decProg_env_4 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «ConIdNone»)]);
        (Pcon (SOME (Short «Some»)) [Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
             Mat (Var (Short «v2»))
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «ConIdUntyped»)]; Var (Short «v3»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «item_with_nums»); Lit (StrLit «ConIdTyped»)];
                    Con (SOME (Short «::»))
                      [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]])])])]) -/
def opt_con_to_display_v : v :=
  Closure (merge_env explorerProg_env_37 (merge_env decProg_env_4 init_env)) (implode (lit "v5"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "ConIdNone")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v4"))],
          ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                ast.Mat (Ident («namespace».Short (implode (lit "v2"))))
                  [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "item_with_num"))),
                              ast.Lit (StrLit (implode (lit "ConIdUntyped")))],
                          Ident («namespace».Short (implode (lit "v3")))]),
                    (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v1"))],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "item_with_nums"))),
                              ast.Lit (StrLit (implode (lit "ConIdTyped")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]])])])])

/- HOL4: explorerProg_env_38 = write «opt_con_to_display» opt_con_to_display_v explorerProg_env_37 -/
def explorerProg_env_38 : sem_env v :=
  write (implode (lit "opt_con_to_display")) opt_con_to_display_v explorerProg_env_37

/- HOL4: add_name_hint_v =
  Closure (merge_env explorerProg_env_38 (merge_env decProg_env_4 init_env)) «v2»
    (Fun «v1»
       (App Strcat
          [Con (SOME (Short «::»))
             [Var (Short «v2»);
              Con (SOME (Short «::»))
                [Lit (StrLit «<»);
                 Con (SOME (Short «::»))
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Lit (StrLit «>»); Con (SOME (Short «[]»)) []]]]]])) -/
def add_name_hint_v : v :=
  Closure (merge_env explorerProg_env_38 (merge_env decProg_env_4 init_env)) (implode (lit "v2"))
    (ast.Fun (implode (lit "v1"))
      (ast.App Strcat
        [ast.Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v2"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.Lit (StrLit (implode (lit "<"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Lit (StrLit (implode (lit ">"))),
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))

/- HOL4: explorerProg_env_39 = write «add_name_hint» add_name_hint_v explorerProg_env_38 -/
def explorerProg_env_39 : sem_env v :=
  write (implode (lit "add_name_hint")) add_name_hint_v explorerProg_env_38

/- HOL4: flat_op_to_display_v =
  Closure (merge_env explorerProg_env_39 (merge_env decProg_env_4 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «Src»)) [Pvar «v1»],App Opapp [Var (Short «op_to_display»); Var (Short «v1»)]);
        (Pcon (SOME (Short «Globalvaralloc»)) [Pvar «v2»],
         App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «GlobalVarAlloc»)]; Var (Short «v2»)]);
        (Pcon (SOME (Short «Globalvarinit»)) [Pvar «v3»],
         App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «GlobalVarInit»)]; Var (Short «v3»)]);
        (Pcon (SOME (Short «Globalvarlookup»)) [Pvar «v4»],
         App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «GlobalVarLookup»)]; Var (Short «v4»)]);
        (Pcon (SOME (Short «Tagleneq»)) [Pvar «v6»; Pvar «v5»],
         App Opapp
           [App Opapp [Var (Short «item_with_nums»); Lit (StrLit «TagLenEq»)];
            Con (SOME (Short «::»))
              [Var (Short «v6»); Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Leneq»)) [Pvar «v7»],
         App Opapp
           [App Opapp [Var (Short «item_with_nums»); Lit (StrLit «LenEq»)];
            Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «El»)) [Pvar «v8»],
         App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «El»)]; Var (Short «v8»)]);
        (Pcon (SOME (Short «Id»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Id»)])]) -/
def flat_op_to_display_v : v :=
  Closure (merge_env explorerProg_env_39 (merge_env decProg_env_4 init_env)) (implode (lit "v9"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Src")))) [ast.Pvar (implode (lit "v1"))],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "op_to_display"))),
              Ident («namespace».Short (implode (lit "v1")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Globalvaralloc")))) [ast.Pvar (implode (lit "v2"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_num"))),
                  ast.Lit (StrLit (implode (lit "GlobalVarAlloc")))],
              Ident («namespace».Short (implode (lit "v2")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Globalvarinit")))) [ast.Pvar (implode (lit "v3"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_num"))),
                  ast.Lit (StrLit (implode (lit "GlobalVarInit")))],
              Ident («namespace».Short (implode (lit "v3")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Globalvarlookup")))) [ast.Pvar (implode (lit "v4"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_num"))),
                  ast.Lit (StrLit (implode (lit "GlobalVarLookup")))],
              Ident («namespace».Short (implode (lit "v4")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Tagleneq"))))
            [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_nums"))),
                  ast.Lit (StrLit (implode (lit "TagLenEq")))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v6"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v5"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (ast.Pcon (some («namespace».Short (implode (lit "Leneq")))) [ast.Pvar (implode (lit "v7"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_nums"))), ast.Lit (StrLit (implode (lit "LenEq")))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v7"))),
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Short (implode (lit "El")))) [ast.Pvar (implode (lit "v8"))],
          ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "item_with_num"))), ast.Lit (StrLit (implode (lit "El")))],
              Ident («namespace».Short (implode (lit "v8")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Id")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Id")))])])

/- HOL4: explorerProg_env_40 = write «flat_op_to_display» flat_op_to_display_v explorerProg_env_39 -/
def explorerProg_env_40 : sem_env v :=
  write (implode (lit "flat_op_to_display")) flat_op_to_display_v explorerProg_env_39

/- HOL4: flat_pat_to_display_list_v =
  Recclosure (merge_env explorerProg_env_40 (merge_env decProg_env_4 init_env))
    [(«flat_pat_to_display»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Pany»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Pany»)]);
         (Pcon (SOME (Short «Pvar»)) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pvar»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Plit»)) [Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Plit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Pcon»)) [Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pcon»);
             App Opapp [Var (Short «flat_pat_to_display_list»); Var (Short «v3»)]]);
         (Pcon (SOME (Short «Pas»)) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pas»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v6»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «string_imp»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Pref»)) [Pvar «v7»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pref»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_pat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_pat_to_display_list»); Var (Short «v1»)]])])] «flat_pat_to_display_list» -/
def flat_pat_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_40 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_pat_to_display"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Pany")))) [],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Pany")))]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pvar")))) [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Plit")))) [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Plit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pcon"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pcon"))),
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pas"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pas"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "string_imp"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pref")))) [ast.Pvar (implode (lit "v7"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pref"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_pat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "flat_pat_to_display_list"))

/- HOL4: flat_pat_to_display_v =
  Recclosure (merge_env explorerProg_env_40 (merge_env decProg_env_4 init_env))
    [(«flat_pat_to_display»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «Pany»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Pany»)]);
         (Pcon (SOME (Short «Pvar»)) [Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pvar»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Plit»)) [Pvar «v2»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Plit»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «lit_to_display»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Pcon»)) [Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pcon»);
             App Opapp [Var (Short «flat_pat_to_display_list»); Var (Short «v3»)]]);
         (Pcon (SOME (Short «Pas»)) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pas»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v6»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «string_imp»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Pref»)) [Pvar «v7»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «Pref»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_pat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_pat_to_display_list»); Var (Short «v1»)]])])] «flat_pat_to_display» -/
def flat_pat_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_40 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_pat_to_display"), implode (lit "v8"),
        ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Pany")))) [],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Pany")))]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pvar")))) [ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pvar"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Plit")))) [ast.Pvar (implode (lit "v2"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Plit"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "lit_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pcon"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pcon"))),
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pas"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pas"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "string_imp"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Pref")))) [ast.Pvar (implode (lit "v7"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Pref"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_pat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "flat_pat_to_display"))

/- HOL4: explorerProg_env_41 =
  write «flat_pat_to_display» flat_pat_to_display_v
    (write «flat_pat_to_display_list» flat_pat_to_display_list_v explorerProg_env_40) -/
def explorerProg_env_41 : sem_env v :=
  write (implode (lit "flat_pat_to_display")) flat_pat_to_display_v
    (write (implode (lit "flat_pat_to_display_list")) flat_pat_to_display_list_v explorerProg_env_40)

/- HOL4: flat_to_display_list_v =
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(«flat_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Short «Raise»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Handle»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v5»)]; Lit (StrLit «handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v4»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v7»)]; Lit (StrLit «lit»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Con»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v10»)]; Lit (StrLit «con»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «opt_con_to_display»); Var (Short «v9»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v8»)]]]);
         (Pcon (SOME (Short «Var_local»)) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Lit (StrLit «var_local»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fun»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fun»)]; Var (Short «v15»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v14»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «App»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v18»)]; Lit (StrLit «app»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_op_to_display»); Var (Short «v17»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v16»)]]]);
         (Pcon (SOME (Short «If»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v22»)]; Lit (StrLit «if»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v21»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v20»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v19»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Mat»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v24»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v23»)]]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v30»)]; Lit (StrLit «let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «string_imp»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v28»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v27»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Letrec»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)]; Var (Short «v33»)];
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v32»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tick»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v35»)]; Lit (StrLit «tick»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_to_display_list»); Var (Short «v1»)]])]);
     («pat_flat_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]])])]);
     («fun_flat_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [App Opapp [Var (Short «string_imp»); Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «string_imp»); Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)];
                                 Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v5»)]])])])])]
    «flat_to_display_list» -/
def flat_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Raise"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))],
                  ast.Lit (StrLit (implode (lit "raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Handle"))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v5")))],
                  ast.Lit (StrLit (implode (lit "handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v3")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Lit"))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  ast.Lit (StrLit (implode (lit "lit"))), ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Short (implode (lit "Con"))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v10")))],
                  ast.Lit (StrLit (implode (lit "con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "opt_con_to_display"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Var_local"))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v12")))],
                  ast.Lit (StrLit (implode (lit "var_local"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Fun"))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "fun")))],
                      Ident («namespace».Short (implode (lit "v15")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "App"))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v18")))],
                  ast.Lit (StrLit (implode (lit "app"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_op_to_display"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v16")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "If"))))
                [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20")),
                  ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v22")))],
                  ast.Lit (StrLit (implode (lit "if"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v21")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Mat"))))
                [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v25")))],
                  ast.Lit (StrLit (implode (lit "mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v23")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Let"))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")),
                  ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v30")))],
                  ast.Lit (StrLit (implode (lit "let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v29"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v26"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "string_imp"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v27")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Letrec"))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "letrec")))],
                      Ident («namespace».Short (implode (lit "v33")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v32")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v31")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tick"))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v35")))],
                  ast.Lit (StrLit (implode (lit "tick"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_flat_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_flat_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "string_imp"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "string_imp"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_to_display_list"))

/- HOL4: flat_to_display_v =
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(«flat_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Short «Raise»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Handle»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v5»)]; Lit (StrLit «handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v4»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v7»)]; Lit (StrLit «lit»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Con»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v10»)]; Lit (StrLit «con»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «opt_con_to_display»); Var (Short «v9»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v8»)]]]);
         (Pcon (SOME (Short «Var_local»)) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Lit (StrLit «var_local»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fun»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fun»)]; Var (Short «v15»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v14»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «App»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v18»)]; Lit (StrLit «app»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_op_to_display»); Var (Short «v17»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v16»)]]]);
         (Pcon (SOME (Short «If»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v22»)]; Lit (StrLit «if»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v21»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v20»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v19»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Mat»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v24»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v23»)]]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v30»)]; Lit (StrLit «let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «string_imp»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v28»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v27»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Letrec»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)]; Var (Short «v33»)];
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v32»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tick»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v35»)]; Lit (StrLit «tick»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_to_display_list»); Var (Short «v1»)]])]);
     («pat_flat_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]])])]);
     («fun_flat_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [App Opapp [Var (Short «string_imp»); Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «string_imp»); Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)];
                                 Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v5»)]])])])])] «flat_to_display» -/
def flat_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Raise"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))],
                  ast.Lit (StrLit (implode (lit "raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Handle"))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v5")))],
                  ast.Lit (StrLit (implode (lit "handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v3")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Lit"))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  ast.Lit (StrLit (implode (lit "lit"))), ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Short (implode (lit "Con"))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v10")))],
                  ast.Lit (StrLit (implode (lit "con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "opt_con_to_display"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Var_local"))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v12")))],
                  ast.Lit (StrLit (implode (lit "var_local"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Fun"))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "fun")))],
                      Ident («namespace».Short (implode (lit "v15")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "App"))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v18")))],
                  ast.Lit (StrLit (implode (lit "app"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_op_to_display"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v16")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "If"))))
                [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20")),
                  ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v22")))],
                  ast.Lit (StrLit (implode (lit "if"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v21")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Mat"))))
                [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v25")))],
                  ast.Lit (StrLit (implode (lit "mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v23")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Let"))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")),
                  ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v30")))],
                  ast.Lit (StrLit (implode (lit "let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v29"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v26"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "string_imp"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v27")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Letrec"))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "letrec")))],
                      Ident («namespace».Short (implode (lit "v33")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v32")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v31")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tick"))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v35")))],
                  ast.Lit (StrLit (implode (lit "tick"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_flat_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_flat_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "string_imp"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "string_imp"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_to_display"))

/- HOL4: fun_flat_to_display_list_v =
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(«flat_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Short «Raise»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Handle»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v5»)]; Lit (StrLit «handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v4»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v7»)]; Lit (StrLit «lit»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Con»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v10»)]; Lit (StrLit «con»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «opt_con_to_display»); Var (Short «v9»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v8»)]]]);
         (Pcon (SOME (Short «Var_local»)) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Lit (StrLit «var_local»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fun»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fun»)]; Var (Short «v15»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v14»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «App»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v18»)]; Lit (StrLit «app»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_op_to_display»); Var (Short «v17»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v16»)]]]);
         (Pcon (SOME (Short «If»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v22»)]; Lit (StrLit «if»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v21»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v20»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v19»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Mat»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v24»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v23»)]]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v30»)]; Lit (StrLit «let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «string_imp»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v28»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v27»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Letrec»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)]; Var (Short «v33»)];
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v32»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tick»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v35»)]; Lit (StrLit «tick»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_to_display_list»); Var (Short «v1»)]])]);
     («pat_flat_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]])])]);
     («fun_flat_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [App Opapp [Var (Short «string_imp»); Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «string_imp»); Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)];
                                 Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v5»)]])])])])]
    «fun_flat_to_display_list» -/
def fun_flat_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Raise"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))],
                  ast.Lit (StrLit (implode (lit "raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Handle"))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v5")))],
                  ast.Lit (StrLit (implode (lit "handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v3")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Lit"))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  ast.Lit (StrLit (implode (lit "lit"))), ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Short (implode (lit "Con"))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v10")))],
                  ast.Lit (StrLit (implode (lit "con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "opt_con_to_display"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Var_local"))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v12")))],
                  ast.Lit (StrLit (implode (lit "var_local"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Fun"))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "fun")))],
                      Ident («namespace».Short (implode (lit "v15")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "App"))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v18")))],
                  ast.Lit (StrLit (implode (lit "app"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_op_to_display"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v16")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "If"))))
                [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20")),
                  ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v22")))],
                  ast.Lit (StrLit (implode (lit "if"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v21")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Mat"))))
                [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v25")))],
                  ast.Lit (StrLit (implode (lit "mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v23")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Let"))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")),
                  ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v30")))],
                  ast.Lit (StrLit (implode (lit "let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v29"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v26"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "string_imp"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v27")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Letrec"))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "letrec")))],
                      Ident («namespace».Short (implode (lit "v33")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v32")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v31")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tick"))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v35")))],
                  ast.Lit (StrLit (implode (lit "tick"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_flat_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_flat_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "string_imp"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "string_imp"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "fun_flat_to_display_list"))

/- HOL4: pat_flat_to_display_list_v =
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(«flat_to_display»,«v36»,
      Mat (Var (Short «v36»))
        [(Pcon (SOME (Short «Raise»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Lit (StrLit «raise»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Handle»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v5»)]; Lit (StrLit «handle»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v4»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v7»)]; Lit (StrLit «lit»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Con»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v10»)]; Lit (StrLit «con»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «opt_con_to_display»); Var (Short «v9»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v8»)]]]);
         (Pcon (SOME (Short «Var_local»)) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Lit (StrLit «var_local»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v11»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fun»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «fun»)]; Var (Short «v15»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «string_imp»); Var (Short «v14»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v13»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «App»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v18»)]; Lit (StrLit «app»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_op_to_display»); Var (Short «v17»)];
                App Opapp [Var (Short «flat_to_display_list»); Var (Short «v16»)]]]);
         (Pcon (SOME (Short «If»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v22»)]; Lit (StrLit «if»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v21»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v20»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v19»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Mat»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v25»)]; Lit (StrLit «mat»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v24»)];
                App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v23»)]]]);
         (Pcon (SOME (Short «Let»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v30»)]; Lit (StrLit «let»);
             Con (SOME (Short «::»))
               [Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Con (SOME (Short «Item»))
                      [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «string_imp»); Var (Short «v26»)]; Con (SOME (Short «[]»)) []]])];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v28»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «flat_to_display»); Var (Short «v27»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Letrec»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Con (SOME (Short «None_1»)) []];
             App Opapp [App Opapp [Var (Short «add_name_hint»); Lit (StrLit «letrec»)]; Var (Short «v33»)];
             Con (SOME (Short «::»))
               [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v32»)]];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «flat_to_display»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tick»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «Some»)) [Var (Short «v35»)]; Lit (StrLit «tick»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «flat_to_display»); Var (Short «v34»)]; Con (SOME (Short «[]»)) []]])]);
     («flat_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_to_display_list»); Var (Short «v1»)]])]);
     («pat_flat_to_display_list»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Tuple»))
                   [Con (SOME (Short «::»))
                      [App Opapp [Var (Short «flat_pat_to_display»); Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]];
                 App Opapp [Var (Short «pat_flat_to_display_list»); Var (Short «v3»)]])])]);
     («fun_flat_to_display_list»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Tuple»))
                       [Con (SOME (Short «::»))
                          [App Opapp [Var (Short «string_imp»); Var (Short «v4»)];
                           Con (SOME (Short «::»))
                             [App Opapp [Var (Short «string_imp»); Var (Short «v2»)];
                              Con (SOME (Short «::»))
                                [App Opapp [Var (Short «flat_to_display»); Var (Short «v1»)];
                                 Con (SOME (Short «[]»)) []]]]];
                     App Opapp [Var (Short «fun_flat_to_display_list»); Var (Short «v5»)]])])])])]
    «pat_flat_to_display_list» -/
def pat_flat_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_41 (merge_env decProg_env_4 init_env))
    [(implode (lit "flat_to_display"), implode (lit "v36"),
        ast.Mat (Ident («namespace».Short (implode (lit "v36"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Raise"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))],
                  ast.Lit (StrLit (implode (lit "raise"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Handle"))))
                [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v5")))],
                  ast.Lit (StrLit (implode (lit "handle"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v3")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Lit"))))
                [ast.Pvar (implode (lit "v7")), ast.Pvar (implode (lit "v6"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v7")))],
                  ast.Lit (StrLit (implode (lit "lit"))), ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
            (ast.Pcon (some («namespace».Short (implode (lit "Con"))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v10")))],
                  ast.Lit (StrLit (implode (lit "con"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "opt_con_to_display"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v8")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Var_local"))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v12")))],
                  ast.Lit (StrLit (implode (lit "var_local"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v11")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Fun"))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "fun")))],
                      Ident («namespace».Short (implode (lit "v15")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "string_imp"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "App"))))
                [ast.Pvar (implode (lit "v18")), ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v18")))],
                  ast.Lit (StrLit (implode (lit "app"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_op_to_display"))),
                          Ident («namespace».Short (implode (lit "v17")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v16")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "If"))))
                [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20")),
                  ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v22")))],
                  ast.Lit (StrLit (implode (lit "if"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v21")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Mat"))))
                [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v25")))],
                  ast.Lit (StrLit (implode (lit "mat"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      ast.App Opapp
                        [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                          Ident («namespace».Short (implode (lit "v23")))]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Let"))))
                [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28")),
                  ast.Pvar (implode (lit "v27"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v30")))],
                  ast.Lit (StrLit (implode (lit "let"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Mat (Ident («namespace».Short (implode (lit "v29"))))
                        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                            ast.App Opapp
                              [Ident («namespace».Short (implode (lit "empty_item"))),
                                ast.Lit (StrLit (implode (lit "none")))]),
                          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v26"))],
                            ast.Con (some («namespace».Short (implode (lit "Item"))))
                              [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                ast.Lit (StrLit (implode (lit "some"))),
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "string_imp"))),
                                        Ident («namespace».Short (implode (lit "v26")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                  Ident («namespace».Short (implode (lit "v27")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Letrec"))))
                [ast.Pvar (implode (lit "v33")), ast.Pvar (implode (lit "v32")), ast.Pvar (implode (lit "v31"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.Con (some («namespace».Short (implode (lit "None_1")))) []],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "add_name_hint"))),
                          ast.Lit (StrLit (implode (lit "letrec")))],
                      Ident («namespace».Short (implode (lit "v33")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                              Ident («namespace».Short (implode (lit "v32")))]],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "flat_to_display"))),
                              Ident («namespace».Short (implode (lit "v31")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tick"))))
                [ast.Pvar (implode (lit "v35")), ast.Pvar (implode (lit "v34"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v35")))],
                  ast.Lit (StrLit (implode (lit "tick"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_display"))),
                          Ident («namespace».Short (implode (lit "v34")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "flat_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "pat_flat_to_display_list"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pat_to_display"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "pat_flat_to_display_list"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "fun_flat_to_display_list"), implode (lit "v7"),
        ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                [ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "string_imp"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "string_imp"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_display"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "fun_flat_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "pat_flat_to_display_list"))

/- HOL4: explorerProg_env_42 =
  write «flat_to_display» flat_to_display_v
    (write «flat_to_display_list» flat_to_display_list_v
       (write «pat_flat_to_display_list» pat_flat_to_display_list_v
          (write «fun_flat_to_display_list» fun_flat_to_display_list_v explorerProg_env_41))) -/
def explorerProg_env_42 : sem_env v :=
  write (implode (lit "flat_to_display")) flat_to_display_v
    (write (implode (lit "flat_to_display_list")) flat_to_display_list_v
      (write (implode (lit "pat_flat_to_display_list")) pat_flat_to_display_list_v
        (write (implode (lit "fun_flat_to_display_list")) fun_flat_to_display_list_v explorerProg_env_41)))

/- HOL4: flat_to_strs_v =
  Closure (merge_env explorerProg_env_42 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Short «map_to_append»);
           App Opapp
             [App Opapp
                [Var (Short «o»); App Opapp [Var (Long «Sexp» (Short «str_tree_to_strings»)); Lit (StrLit «\n\n»)]];
              App Opapp [App Opapp [Var (Short «o»); Var (Short «display_to_str_tree»)]; Var (Short «flat_to_display»)]]];
        Var (Short «v1»)]) -/
def flat_to_strs_v : v :=
  Closure (merge_env explorerProg_env_42 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident («namespace».Short (implode (lit "map_to_append"))),
            ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "o"))),
                    ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "Sexp"))
                            («namespace».Short (implode (lit "str_tree_to_strings")))),
                        ast.Lit (StrLit (implode (lit "\n\n")))]],
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "o"))),
                        Ident («namespace».Short (implode (lit "display_to_str_tree")))],
                    Ident («namespace».Short (implode (lit "flat_to_display")))]]],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: explorerProg_env_43 = write «flat_to_strs» flat_to_strs_v explorerProg_env_42 -/
def explorerProg_env_43 : sem_env v := write (implode (lit "flat_to_strs")) flat_to_strs_v explorerProg_env_42

/- HOL4: explorerProg_env_44 =
  write_cons «Configgc» (0,TypeStamp «Configgc» 81 27)
    (write_cons «Finalisecons» (0,TypeStamp «Finalisecons» 81 26)
       (write_cons «Updatecons» (0,TypeStamp «Updatecons» 81 25)
          (write_cons «Mutcons» (2,TypeStamp «Mutcons» 81 24)
             (write_cons «Boundscheckbyte» (1,TypeStamp «Boundscheckbyte» 81 23)
                (write_cons «Boundscheckbit» (0,TypeStamp «Boundscheckbit» 81 22)
                   (write_cons «Boundscheckarray» (0,TypeStamp «Boundscheckarray» 81 21)
                      (write_cons «Xorbyte» (0,TypeStamp «Xorbyte» 81 20)
                         (write_cons «Stringcmp» (2,TypeStamp «Stringcmp» 81 19)
                            (write_cons «Derefbytevec» (0,TypeStamp «Derefbytevec» 81 18)
                               (write_cons «Lengthbytevec» (0,TypeStamp «Lengthbytevec» 81 17)
                                  (write_cons «Tolistbyte» (0,TypeStamp «Tolistbyte» 81 16)
                                     (write_cons «Fromlistbyte» (0,TypeStamp «Fromlistbyte» 81 15)
                                        (write_cons «Copybyte» (1,TypeStamp «Copybyte» 81 14)
                                           (write_cons «Copyword» (1,TypeStamp «Copyword» 81 13)
                                              (write_cons «Concatbytevec» (0,TypeStamp «Concatbytevec» 81 12)
                                                 (write_cons «Updatebit» (0,TypeStamp «Updatebit» 81 11)
                                                    (write_cons «Derefbit» (0,TypeStamp «Derefbit» 81 10)
                                                       (write_cons «Updatebyte» (0,TypeStamp «Updatebyte» 81 9)
                                                          (write_cons «Derefbyte» (0,TypeStamp «Derefbyte» 81 8)
                                                             (write_cons «Scanbyte» (1,TypeStamp «Scanbyte» 81 7)
                                                                (write_cons «Refarray» (0,TypeStamp «Refarray» 81 6)
                                                                   (write_cons «Refbyte» (1,TypeStamp «Refbyte» 81 5)
                                                                      (write_cons «Lengthbyte»
                                                                         (0,TypeStamp «Lengthbyte» 81 4)
                                                                         (write_cons «Length»
                                                                            (0,TypeStamp «Length» 81 3)
                                                                            (write_cons «El_1» (0,TypeStamp «El_1» 81 2)
                                                                               (write_cons «Update»
                                                                                  (0,TypeStamp «Update» 81 1)
                                                                                  (write_cons «Ref»
                                                                                     (0,TypeStamp «Ref» 81 0)
                                                                                     explorerProg_env_43))))))))))))))))))))))))))) -/
def explorerProg_env_44 : sem_env v :=
  write_cons (implode (lit "Configgc")) (0, TypeStamp (implode (lit "Configgc")) 81 27)
    (write_cons (implode (lit "Finalisecons")) (0, TypeStamp (implode (lit "Finalisecons")) 81 26)
      (write_cons (implode (lit "Updatecons")) (0, TypeStamp (implode (lit "Updatecons")) 81 25)
        (write_cons (implode (lit "Mutcons")) (2, TypeStamp (implode (lit "Mutcons")) 81 24)
          (write_cons (implode (lit "Boundscheckbyte")) (1, TypeStamp (implode (lit "Boundscheckbyte")) 81 23)
            (write_cons (implode (lit "Boundscheckbit")) (0, TypeStamp (implode (lit "Boundscheckbit")) 81 22)
              (write_cons (implode (lit "Boundscheckarray")) (0, TypeStamp (implode (lit "Boundscheckarray")) 81 21)
                (write_cons (implode (lit "Xorbyte")) (0, TypeStamp (implode (lit "Xorbyte")) 81 20)
                  (write_cons (implode (lit "Stringcmp")) (2, TypeStamp (implode (lit "Stringcmp")) 81 19)
                    (write_cons (implode (lit "Derefbytevec")) (0, TypeStamp (implode (lit "Derefbytevec")) 81 18)
                      (write_cons (implode (lit "Lengthbytevec")) (0, TypeStamp (implode (lit "Lengthbytevec")) 81 17)
                        (write_cons (implode (lit "Tolistbyte")) (0, TypeStamp (implode (lit "Tolistbyte")) 81 16)
                          (write_cons (implode (lit "Fromlistbyte")) (0, TypeStamp (implode (lit "Fromlistbyte")) 81 15)
                            (write_cons (implode (lit "Copybyte")) (1, TypeStamp (implode (lit "Copybyte")) 81 14)
                              (write_cons (implode (lit "Copyword")) (1, TypeStamp (implode (lit "Copyword")) 81 13)
                                (write_cons (implode (lit "Concatbytevec"))
                                  (0, TypeStamp (implode (lit "Concatbytevec")) 81 12)
                                  (write_cons (implode (lit "Updatebit"))
                                    (0, TypeStamp (implode (lit "Updatebit")) 81 11)
                                    (write_cons (implode (lit "Derefbit"))
                                      (0, TypeStamp (implode (lit "Derefbit")) 81 10)
                                      (write_cons (implode (lit "Updatebyte"))
                                        (0, TypeStamp (implode (lit "Updatebyte")) 81 9)
                                        (write_cons (implode (lit "Derefbyte"))
                                          (0, TypeStamp (implode (lit "Derefbyte")) 81 8)
                                          (write_cons (implode (lit "Scanbyte"))
                                            (1, TypeStamp (implode (lit "Scanbyte")) 81 7)
                                            (write_cons (implode (lit "Refarray"))
                                              (0, TypeStamp (implode (lit "Refarray")) 81 6)
                                              (write_cons (implode (lit "Refbyte"))
                                                (1, TypeStamp (implode (lit "Refbyte")) 81 5)
                                                (write_cons (implode (lit "Lengthbyte"))
                                                  (0, TypeStamp (implode (lit "Lengthbyte")) 81 4)
                                                  (write_cons (implode (lit "Length"))
                                                    (0, TypeStamp (implode (lit "Length")) 81 3)
                                                    (write_cons (implode (lit "El_1"))
                                                      (0, TypeStamp (implode (lit "El_1")) 81 2)
                                                      (write_cons (implode (lit "Update"))
                                                        (0, TypeStamp (implode (lit "Update")) 81 1)
                                                        (write_cons (implode (lit "Ref"))
                                                          (0, TypeStamp (implode (lit "Ref")) 81 0)
                                                          explorerProg_env_43)))))))))))))))))))))))))))

/- HOL4: explorerProg_env_45 =
  write_cons «Setglobalsptr» (0,TypeStamp «Setglobalsptr» 82 4)
    (write_cons «Globalsptr» (0,TypeStamp «Globalsptr» 82 3)
       (write_cons «Allocglobal» (0,TypeStamp «Allocglobal» 82 2)
          (write_cons «Setglobal» (1,TypeStamp «Setglobal» 82 1)
             (write_cons «Global» (1,TypeStamp «Global» 82 0) explorerProg_env_44)))) -/
def explorerProg_env_45 : sem_env v :=
  write_cons (implode (lit "Setglobalsptr")) (0, TypeStamp (implode (lit "Setglobalsptr")) 82 4)
    (write_cons (implode (lit "Globalsptr")) (0, TypeStamp (implode (lit "Globalsptr")) 82 3)
      (write_cons (implode (lit "Allocglobal")) (0, TypeStamp (implode (lit "Allocglobal")) 82 2)
        (write_cons (implode (lit "Setglobal")) (1, TypeStamp (implode (lit "Setglobal")) 82 1)
          (write_cons (implode (lit "Global")) (1, TypeStamp (implode (lit "Global")) 82 0) explorerProg_env_44))))

/- HOL4: explorerProg_env_46 =
  write_cons «W64» (1,TypeStamp «W64» 83 3)
    (write_cons «Str» (1,TypeStamp «Str» 83 2)
       (write_cons «Int_1» (1,TypeStamp «Int_1» 83 1)
          (write_cons «Con_1» (2,TypeStamp «Con_1» 83 0) explorerProg_env_45))) -/
def explorerProg_env_46 : sem_env v :=
  write_cons (implode (lit "W64")) (1, TypeStamp (implode (lit "W64")) 83 3)
    (write_cons (implode (lit "Str")) (1, TypeStamp (implode (lit "Str")) 83 2)
      (write_cons (implode (lit "Int_1")) (1, TypeStamp (implode (lit "Int_1")) 83 1)
        (write_cons (implode (lit "Con_1")) (2, TypeStamp (implode (lit "Con_1")) 83 0) explorerProg_env_45)))

/- HOL4: explorerProg_env_47 =
  write_cons «Constword64» (1,TypeStamp «Constword64» 84 3)
    (write_cons «Conststr» (1,TypeStamp «Conststr» 84 2)
       (write_cons «Constint» (1,TypeStamp «Constint» 84 1)
          (write_cons «Constcons» (2,TypeStamp «Constcons» 84 0) explorerProg_env_46))) -/
def explorerProg_env_47 : sem_env v :=
  write_cons (implode (lit "Constword64")) (1, TypeStamp (implode (lit "Constword64")) 84 3)
    (write_cons (implode (lit "Conststr")) (1, TypeStamp (implode (lit "Conststr")) 84 2)
      (write_cons (implode (lit "Constint")) (1, TypeStamp (implode (lit "Constint")) 84 1)
        (write_cons (implode (lit "Constcons")) (2, TypeStamp (implode (lit "Constcons")) 84 0) explorerProg_env_46)))

/- HOL4: explorerProg_env_48 =
  write_cons «Build» (1,TypeStamp «Build» 85 17)
    (write_cons «Equalconst» (1,TypeStamp «Equalconst» 85 16)
       (write_cons «Ptrequal» (0,TypeStamp «Ptrequal» 85 15)
          (write_cons «Polycompare» (0,TypeStamp «Polycompare» 85 14)
             (write_cons «Equal_2» (0,TypeStamp «Equal_2» 85 13)
                (write_cons «Constant» (1,TypeStamp «Constant» 85 12)
                   (write_cons «Listappend» (0,TypeStamp «Listappend» 85 11)
                      (write_cons «Fromlist» (1,TypeStamp «Fromlist» 85 10)
                         (write_cons «Consextend» (1,TypeStamp «Consextend» 85 9)
                            (write_cons «Boundscheckblock» (0,TypeStamp «Boundscheckblock» 85 8)
                               (write_cons «Boolnot» (0,TypeStamp «Boolnot» 85 7)
                                  (write_cons «Booltest» (1,TypeStamp «Booltest» 85 6)
                                     (write_cons «Lengthblock» (0,TypeStamp «Lengthblock» 85 5)
                                        (write_cons «Tageq» (1,TypeStamp «Tageq» 85 4)
                                           (write_cons «Leneq_1» (1,TypeStamp «Leneq_1» 85 3)
                                              (write_cons «Tagleneq_1» (2,TypeStamp «Tagleneq_1» 85 2)
                                                 (write_cons «Elemat» (1,TypeStamp «Elemat» 85 1)
                                                    (write_cons «Cons_1» (1,TypeStamp «Cons_1» 85 0)
                                                       explorerProg_env_47))))))))))))))))) -/
def explorerProg_env_48 : sem_env v :=
  write_cons (implode (lit "Build")) (1, TypeStamp (implode (lit "Build")) 85 17)
    (write_cons (implode (lit "Equalconst")) (1, TypeStamp (implode (lit "Equalconst")) 85 16)
      (write_cons (implode (lit "Ptrequal")) (0, TypeStamp (implode (lit "Ptrequal")) 85 15)
        (write_cons (implode (lit "Polycompare")) (0, TypeStamp (implode (lit "Polycompare")) 85 14)
          (write_cons (implode (lit "Equal_2")) (0, TypeStamp (implode (lit "Equal_2")) 85 13)
            (write_cons (implode (lit "Constant")) (1, TypeStamp (implode (lit "Constant")) 85 12)
              (write_cons (implode (lit "Listappend")) (0, TypeStamp (implode (lit "Listappend")) 85 11)
                (write_cons (implode (lit "Fromlist")) (1, TypeStamp (implode (lit "Fromlist")) 85 10)
                  (write_cons (implode (lit "Consextend")) (1, TypeStamp (implode (lit "Consextend")) 85 9)
                    (write_cons (implode (lit "Boundscheckblock"))
                      (0, TypeStamp (implode (lit "Boundscheckblock")) 85 8)
                      (write_cons (implode (lit "Boolnot")) (0, TypeStamp (implode (lit "Boolnot")) 85 7)
                        (write_cons (implode (lit "Booltest")) (1, TypeStamp (implode (lit "Booltest")) 85 6)
                          (write_cons (implode (lit "Lengthblock")) (0, TypeStamp (implode (lit "Lengthblock")) 85 5)
                            (write_cons (implode (lit "Tageq")) (1, TypeStamp (implode (lit "Tageq")) 85 4)
                              (write_cons (implode (lit "Leneq_1")) (1, TypeStamp (implode (lit "Leneq_1")) 85 3)
                                (write_cons (implode (lit "Tagleneq_1"))
                                  (2, TypeStamp (implode (lit "Tagleneq_1")) 85 2)
                                  (write_cons (implode (lit "Elemat")) (1, TypeStamp (implode (lit "Elemat")) 85 1)
                                    (write_cons (implode (lit "Cons_1")) (1, TypeStamp (implode (lit "Cons_1")) 85 0)
                                      explorerProg_env_47)))))))))))))))))

/- HOL4: explorerProg_env_49 = write_cons «Fp_fma» (0,TypeStamp «Fp_fma» 86 0) explorerProg_env_48 -/
def explorerProg_env_49 : sem_env v :=
  write_cons (implode (lit "Fp_fma")) (0, TypeStamp (implode (lit "Fp_fma")) 86 0) explorerProg_env_48

/- HOL4: explorerProg_env_50 =
  write_cons «Fp_div» (0,TypeStamp «Fp_div» 87 3)
    (write_cons «Fp_mul» (0,TypeStamp «Fp_mul» 87 2)
       (write_cons «Fp_sub» (0,TypeStamp «Fp_sub» 87 1)
          (write_cons «Fp_add» (0,TypeStamp «Fp_add» 87 0) explorerProg_env_49))) -/
def explorerProg_env_50 : sem_env v :=
  write_cons (implode (lit "Fp_div")) (0, TypeStamp (implode (lit "Fp_div")) 87 3)
    (write_cons (implode (lit "Fp_mul")) (0, TypeStamp (implode (lit "Fp_mul")) 87 2)
      (write_cons (implode (lit "Fp_sub")) (0, TypeStamp (implode (lit "Fp_sub")) 87 1)
        (write_cons (implode (lit "Fp_add")) (0, TypeStamp (implode (lit "Fp_add")) 87 0) explorerProg_env_49)))

/- HOL4: explorerProg_env_51 =
  write_cons «Fp_sqrt» (0,TypeStamp «Fp_sqrt» 88 2)
    (write_cons «Fp_neg» (0,TypeStamp «Fp_neg» 88 1)
       (write_cons «Fp_abs» (0,TypeStamp «Fp_abs» 88 0) explorerProg_env_50)) -/
def explorerProg_env_51 : sem_env v :=
  write_cons (implode (lit "Fp_sqrt")) (0, TypeStamp (implode (lit "Fp_sqrt")) 88 2)
    (write_cons (implode (lit "Fp_neg")) (0, TypeStamp (implode (lit "Fp_neg")) 88 1)
      (write_cons (implode (lit "Fp_abs")) (0, TypeStamp (implode (lit "Fp_abs")) 88 0) explorerProg_env_50))

/- HOL4: explorerProg_env_52 =
  write_cons «Fp_equal» (0,TypeStamp «Fp_equal» 89 4)
    (write_cons «Fp_greaterequal» (0,TypeStamp «Fp_greaterequal» 89 3)
       (write_cons «Fp_greater» (0,TypeStamp «Fp_greater» 89 2)
          (write_cons «Fp_lessequal» (0,TypeStamp «Fp_lessequal» 89 1)
             (write_cons «Fp_less» (0,TypeStamp «Fp_less» 89 0) explorerProg_env_51)))) -/
def explorerProg_env_52 : sem_env v :=
  write_cons (implode (lit "Fp_equal")) (0, TypeStamp (implode (lit "Fp_equal")) 89 4)
    (write_cons (implode (lit "Fp_greaterequal")) (0, TypeStamp (implode (lit "Fp_greaterequal")) 89 3)
      (write_cons (implode (lit "Fp_greater")) (0, TypeStamp (implode (lit "Fp_greater")) 89 2)
        (write_cons (implode (lit "Fp_lessequal")) (0, TypeStamp (implode (lit "Fp_lessequal")) 89 1)
          (write_cons (implode (lit "Fp_less")) (0, TypeStamp (implode (lit "Fp_less")) 89 0) explorerProg_env_51))))

/- HOL4: explorerProg_env_53 =
  write_cons «Sub_1» (0,TypeStamp «Sub_1» 90 4)
    (write_cons «Add_1» (0,TypeStamp «Add_1» 90 3)
       (write_cons «Xor_1» (0,TypeStamp «Xor_1» 90 2)
          (write_cons «Orw» (0,TypeStamp «Orw» 90 1)
             (write_cons «Andw» (0,TypeStamp «Andw» 90 0) explorerProg_env_52)))) -/
def explorerProg_env_53 : sem_env v :=
  write_cons (implode (lit "Sub_1")) (0, TypeStamp (implode (lit "Sub_1")) 90 4)
    (write_cons (implode (lit "Add_1")) (0, TypeStamp (implode (lit "Add_1")) 90 3)
      (write_cons (implode (lit "Xor_1")) (0, TypeStamp (implode (lit "Xor_1")) 90 2)
        (write_cons (implode (lit "Orw")) (0, TypeStamp (implode (lit "Orw")) 90 1)
          (write_cons (implode (lit "Andw")) (0, TypeStamp (implode (lit "Andw")) 90 0) explorerProg_env_52))))

/- HOL4: explorerProg_env_54 =
  write_cons «Fp_top» (1,TypeStamp «Fp_top» 91 10)
    (write_cons «Fp_bop» (1,TypeStamp «Fp_bop» 91 9)
       (write_cons «Fp_uop» (1,TypeStamp «Fp_uop» 91 8)
          (write_cons «Fp_cmp» (1,TypeStamp «Fp_cmp» 91 7)
             (write_cons «Wordfromword» (1,TypeStamp «Wordfromword» 91 6)
                (write_cons «Wordtoint» (0,TypeStamp «Wordtoint» 91 5)
                   (write_cons «Wordfromint» (0,TypeStamp «Wordfromint» 91 4)
                      (write_cons «Wordtest» (2,TypeStamp «Wordtest» 91 3)
                         (write_cons «Wordshiftvar» (2,TypeStamp «Wordshiftvar» 91 2)
                            (write_cons «Wordshift» (3,TypeStamp «Wordshift» 91 1)
                               (write_cons «Wordopw» (2,TypeStamp «Wordopw» 91 0) explorerProg_env_53)))))))))) -/
def explorerProg_env_54 : sem_env v :=
  write_cons (implode (lit "Fp_top")) (1, TypeStamp (implode (lit "Fp_top")) 91 10)
    (write_cons (implode (lit "Fp_bop")) (1, TypeStamp (implode (lit "Fp_bop")) 91 9)
      (write_cons (implode (lit "Fp_uop")) (1, TypeStamp (implode (lit "Fp_uop")) 91 8)
        (write_cons (implode (lit "Fp_cmp")) (1, TypeStamp (implode (lit "Fp_cmp")) 91 7)
          (write_cons (implode (lit "Wordfromword")) (1, TypeStamp (implode (lit "Wordfromword")) 91 6)
            (write_cons (implode (lit "Wordtoint")) (0, TypeStamp (implode (lit "Wordtoint")) 91 5)
              (write_cons (implode (lit "Wordfromint")) (0, TypeStamp (implode (lit "Wordfromint")) 91 4)
                (write_cons (implode (lit "Wordtest")) (2, TypeStamp (implode (lit "Wordtest")) 91 3)
                  (write_cons (implode (lit "Wordshiftvar")) (2, TypeStamp (implode (lit "Wordshiftvar")) 91 2)
                    (write_cons (implode (lit "Wordshift")) (3, TypeStamp (implode (lit "Wordshift")) 91 1)
                      (write_cons (implode (lit "Wordopw")) (2, TypeStamp (implode (lit "Wordopw")) 91 0)
                        explorerProg_env_53))))))))))

/- HOL4: explorerProg_env_55 =
  write_cons «Smallequal» (0,TypeStamp «Smallequal» 92 9)
    (write_cons «Smallgreatereq» (0,TypeStamp «Smallgreatereq» 92 8)
       (write_cons «Smallgreater» (0,TypeStamp «Smallgreater» 92 7)
          (write_cons «Smalllesseq» (0,TypeStamp «Smalllesseq» 92 6)
             (write_cons «Smallless» (0,TypeStamp «Smallless» 92 5)
                (write_cons «Smallmod» (0,TypeStamp «Smallmod» 92 4)
                   (write_cons «Smalldiv» (0,TypeStamp «Smalldiv» 92 3)
                      (write_cons «Smallmult» (0,TypeStamp «Smallmult» 92 2)
                         (write_cons «Smallsub» (0,TypeStamp «Smallsub» 92 1)
                            (write_cons «Smalladd» (0,TypeStamp «Smalladd» 92 0) explorerProg_env_54))))))))) -/
def explorerProg_env_55 : sem_env v :=
  write_cons (implode (lit "Smallequal")) (0, TypeStamp (implode (lit "Smallequal")) 92 9)
    (write_cons (implode (lit "Smallgreatereq")) (0, TypeStamp (implode (lit "Smallgreatereq")) 92 8)
      (write_cons (implode (lit "Smallgreater")) (0, TypeStamp (implode (lit "Smallgreater")) 92 7)
        (write_cons (implode (lit "Smalllesseq")) (0, TypeStamp (implode (lit "Smalllesseq")) 92 6)
          (write_cons (implode (lit "Smallless")) (0, TypeStamp (implode (lit "Smallless")) 92 5)
            (write_cons (implode (lit "Smallmod")) (0, TypeStamp (implode (lit "Smallmod")) 92 4)
              (write_cons (implode (lit "Smalldiv")) (0, TypeStamp (implode (lit "Smalldiv")) 92 3)
                (write_cons (implode (lit "Smallmult")) (0, TypeStamp (implode (lit "Smallmult")) 92 2)
                  (write_cons (implode (lit "Smallsub")) (0, TypeStamp (implode (lit "Smallsub")) 92 1)
                    (write_cons (implode (lit "Smalladd")) (0, TypeStamp (implode (lit "Smalladd")) 92 0)
                      explorerProg_env_54)))))))))

/- HOL4: explorerProg_env_56 =
  write_cons «Smallnum» (1,TypeStamp «Smallnum» 93 11)
    (write_cons «Issmallnum» (1,TypeStamp «Issmallnum» 93 10)
       (write_cons «Greatereq» (0,TypeStamp «Greatereq» 93 9)
          (write_cons «Greater_1» (0,TypeStamp «Greater_1» 93 8)
             (write_cons «Lesseq» (0,TypeStamp «Lesseq» 93 7)
                (write_cons «Less_2» (0,TypeStamp «Less_2» 93 6)
                   (write_cons «Mod» (0,TypeStamp «Mod» 93 5)
                      (write_cons «Div_2» (0,TypeStamp «Div_2» 93 4)
                         (write_cons «Mult» (0,TypeStamp «Mult» 93 3)
                            (write_cons «Sub_2» (0,TypeStamp «Sub_2» 93 2)
                               (write_cons «Add_2» (0,TypeStamp «Add_2» 93 1)
                                  (write_cons «Const_2» (1,TypeStamp «Const_2» 93 0) explorerProg_env_55))))))))))) -/
def explorerProg_env_56 : sem_env v :=
  write_cons (implode (lit "Smallnum")) (1, TypeStamp (implode (lit "Smallnum")) 93 11)
    (write_cons (implode (lit "Issmallnum")) (1, TypeStamp (implode (lit "Issmallnum")) 93 10)
      (write_cons (implode (lit "Greatereq")) (0, TypeStamp (implode (lit "Greatereq")) 93 9)
        (write_cons (implode (lit "Greater_1")) (0, TypeStamp (implode (lit "Greater_1")) 93 8)
          (write_cons (implode (lit "Lesseq")) (0, TypeStamp (implode (lit "Lesseq")) 93 7)
            (write_cons (implode (lit "Less_2")) (0, TypeStamp (implode (lit "Less_2")) 93 6)
              (write_cons (implode (lit "Mod")) (0, TypeStamp (implode (lit "Mod")) 93 5)
                (write_cons (implode (lit "Div_2")) (0, TypeStamp (implode (lit "Div_2")) 93 4)
                  (write_cons (implode (lit "Mult")) (0, TypeStamp (implode (lit "Mult")) 93 3)
                    (write_cons (implode (lit "Sub_2")) (0, TypeStamp (implode (lit "Sub_2")) 93 2)
                      (write_cons (implode (lit "Add_2")) (0, TypeStamp (implode (lit "Add_2")) 93 1)
                        (write_cons (implode (lit "Const_2")) (1, TypeStamp (implode (lit "Const_2")) 93 0)
                          explorerProg_env_55)))))))))))

/- HOL4: explorerProg_env_57 =
  write_cons «Thunkop» (1,TypeStamp «Thunkop» 94 8)
    (write_cons «Install» (0,TypeStamp «Install» 94 7)
       (write_cons «Memop» (1,TypeStamp «Memop» 94 6)
          (write_cons «Globop» (1,TypeStamp «Globop» 94 5)
             (write_cons «Blockop» (1,TypeStamp «Blockop» 94 4)
                (write_cons «Wordop» (1,TypeStamp «Wordop» 94 3)
                   (write_cons «Intop» (1,TypeStamp «Intop» 94 2)
                      (write_cons «Ffi» (1,TypeStamp «Ffi» 94 1)
                         (write_cons «Label» (1,TypeStamp «Label» 94 0) explorerProg_env_56)))))))) -/
def explorerProg_env_57 : sem_env v :=
  write_cons (implode (lit "Thunkop")) (1, TypeStamp (implode (lit "Thunkop")) 94 8)
    (write_cons (implode (lit "Install")) (0, TypeStamp (implode (lit "Install")) 94 7)
      (write_cons (implode (lit "Memop")) (1, TypeStamp (implode (lit "Memop")) 94 6)
        (write_cons (implode (lit "Globop")) (1, TypeStamp (implode (lit "Globop")) 94 5)
          (write_cons (implode (lit "Blockop")) (1, TypeStamp (implode (lit "Blockop")) 94 4)
            (write_cons (implode (lit "Wordop")) (1, TypeStamp (implode (lit "Wordop")) 94 3)
              (write_cons (implode (lit "Intop")) (1, TypeStamp (implode (lit "Intop")) 94 2)
                (write_cons (implode (lit "Ffi")) (1, TypeStamp (implode (lit "Ffi")) 94 1)
                  (write_cons (implode (lit "Label")) (1, TypeStamp (implode (lit "Label")) 94 0)
                    explorerProg_env_56))))))))

/- HOL4: attach_name_v =
  Closure (merge_env explorerProg_env_57 (merge_env decProg_env_4 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «None»)) [],Lit (StrLit «none»));
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
              [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                App Strcat
                  [Con (SOME (Short «::»))
                     [Var (Short «v1»);
                      Con (SOME (Short «::»))
                        [Lit (StrLit «@»);
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)];
                            Con (SOME (Short «[]»)) []]]]])])])) -/
def attach_name_v : v :=
  Closure (merge_env explorerProg_env_57 (merge_env decProg_env_4 init_env)) (implode (lit "v3"))
    (ast.Fun (implode (lit "v4"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "none")))),
          (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v2"))],
            ast.Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))])
              [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                  ast.App Opapp
                    [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                      Ident («namespace».Short (implode (lit "v2")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v1"))],
                  ast.App Strcat
                    [ast.Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v1"))),
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "@"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Int"))
                                          («namespace».Short (implode (lit "toString")))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]))

/- HOL4: explorerProg_env_58 = write «attach_name» attach_name_v explorerProg_env_57 -/
def explorerProg_env_58 : sem_env v := write (implode (lit "attach_name")) attach_name_v explorerProg_env_57

/- HOL4: int_to_display_v =
  Closure (merge_env explorerProg_env_58 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»)) [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def int_to_display_v : v :=
  Closure (merge_env explorerProg_env_58 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
      [ast.App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: explorerProg_env_59 = write «int_to_display» int_to_display_v explorerProg_env_58 -/
def explorerProg_env_59 : sem_env v :=
  write (implode (lit "int_to_display")) int_to_display_v explorerProg_env_58

/- HOL4: bool_to_display_v =
  Closure (merge_env explorerProg_env_59 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp [Var (Short «empty_item»); If (Var (Short «v1»)) (Lit (StrLit «True»)) (Lit (StrLit «False»))]) -/
def bool_to_display_v : v :=
  Closure (merge_env explorerProg_env_59 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [Ident («namespace».Short (implode (lit "empty_item"))),
        ast.If (Ident («namespace».Short (implode (lit "v1")))) (ast.Lit (StrLit (implode (lit "True"))))
          (ast.Lit (StrLit (implode (lit "False"))))])

/- HOL4: explorerProg_env_60 = write «bool_to_display» bool_to_display_v explorerProg_env_59 -/
def explorerProg_env_60 : sem_env v :=
  write (implode (lit "bool_to_display")) bool_to_display_v explorerProg_env_59

/- HOL4: word_size_to_display_v =
  Closure (merge_env explorerProg_env_60 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «W8»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «W8»)]);
        (Pcon (SOME (Long «Ast» (Short «W64»))) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «W64»)])]) -/
def word_size_to_display_v : v :=
  Closure (merge_env explorerProg_env_60 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "W8")))]),
        (ast.Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "W64")))])])

/- HOL4: explorerProg_env_61 = write «word_size_to_display» word_size_to_display_v explorerProg_env_60 -/
def explorerProg_env_61 : sem_env v :=
  write (implode (lit "word_size_to_display")) word_size_to_display_v explorerProg_env_60

/- HOL4: opw_to_display_v =
  Closure (merge_env explorerProg_env_61 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Andw»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Andw»)]);
        (Pcon (SOME (Short «Orw»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Orw»)]);
        (Pcon (SOME (Short «Xor_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Xor»)]);
        (Pcon (SOME (Short «Add_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Add»)]);
        (Pcon (SOME (Short «Sub_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «Sub»)])]) -/
def opw_to_display_v : v :=
  Closure (merge_env explorerProg_env_61 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Andw")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Andw")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Orw")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Orw")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Xor_1")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Xor")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Add_1")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Add")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Sub_1")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "Sub")))])])

/- HOL4: explorerProg_env_62 = write «opw_to_display» opw_to_display_v explorerProg_env_61 -/
def explorerProg_env_62 : sem_env v :=
  write (implode (lit "opw_to_display")) opw_to_display_v explorerProg_env_61

/- HOL4: fp_cmp_to_display_v =
  Closure (merge_env explorerProg_env_62 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Fp_less»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Less»)]);
        (Pcon (SOME (Short «Fp_lessequal»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_LessEqual»)]);
        (Pcon (SOME (Short «Fp_greater»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Greater»)]);
        (Pcon (SOME (Short «Fp_greaterequal»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_GreaterEqual»)]);
        (Pcon (SOME (Short «Fp_equal»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Equal»)])]) -/
def fp_cmp_to_display_v : v :=
  Closure (merge_env explorerProg_env_62 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Fp_less")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Less")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_lessequal")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_LessEqual")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_greater")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Greater")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_greaterequal")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))),
              ast.Lit (StrLit (implode (lit "FP_GreaterEqual")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_equal")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Equal")))])])

/- HOL4: explorerProg_env_63 = write «fp_cmp_to_display» fp_cmp_to_display_v explorerProg_env_62 -/
def explorerProg_env_63 : sem_env v :=
  write (implode (lit "fp_cmp_to_display")) fp_cmp_to_display_v explorerProg_env_62

/- HOL4: fp_uop_to_display_v =
  Closure (merge_env explorerProg_env_63 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Fp_abs»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Abs»)]);
        (Pcon (SOME (Short «Fp_neg»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Neg»)]);
        (Pcon (SOME (Short «Fp_sqrt»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Sqrt»)])]) -/
def fp_uop_to_display_v : v :=
  Closure (merge_env explorerProg_env_63 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Fp_abs")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Abs")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_neg")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Neg")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_sqrt")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Sqrt")))])])

/- HOL4: explorerProg_env_64 = write «fp_uop_to_display» fp_uop_to_display_v explorerProg_env_63 -/
def explorerProg_env_64 : sem_env v :=
  write (implode (lit "fp_uop_to_display")) fp_uop_to_display_v explorerProg_env_63

/- HOL4: fp_bop_to_display_v =
  Closure (merge_env explorerProg_env_64 (merge_env decProg_env_4 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Fp_add»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Add»)]);
        (Pcon (SOME (Short «Fp_sub»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Sub»)]);
        (Pcon (SOME (Short «Fp_mul»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Mul»)]);
        (Pcon (SOME (Short «Fp_div»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Div»)])]) -/
def fp_bop_to_display_v : v :=
  Closure (merge_env explorerProg_env_64 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Fp_add")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Add")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_sub")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Sub")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_mul")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Mul")))]),
        (ast.Pcon (some («namespace».Short (implode (lit "Fp_div")))) [],
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Div")))])])

/- HOL4: explorerProg_env_65 = write «fp_bop_to_display» fp_bop_to_display_v explorerProg_env_64 -/
def explorerProg_env_65 : sem_env v :=
  write (implode (lit "fp_bop_to_display")) fp_bop_to_display_v explorerProg_env_64

/- HOL4: fp_top_to_display_v =
  Closure (merge_env explorerProg_env_65 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp [Var (Short «empty_item»); Lit (StrLit «FP_Fma»)]) -/
def fp_top_to_display_v : v :=
  Closure (merge_env explorerProg_env_65 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "FP_Fma")))])

/- HOL4: explorerProg_env_66 = write «fp_top_to_display» fp_top_to_display_v explorerProg_env_65 -/
def explorerProg_env_66 : sem_env v :=
  write (implode (lit "fp_top_to_display")) fp_top_to_display_v explorerProg_env_65

/- HOL4: const_to_display_list_v =
  Recclosure (merge_env explorerProg_env_66 (merge_env decProg_env_4 init_env))
    [(«const_to_display»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Constcons»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstCons»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «num_to_display»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «const_to_display_list»); Var (Short «v1»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Constint»)) [Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstInt»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «int_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Conststr»)) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstStr»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»))
                  [App Strcat
                     [Con (SOME (Short «::»))
                        [Lit (StrLit «\"»);
                         Con (SOME (Short «::»))
                           [Var (Short «v4»); Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Constword64»)) [Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstWord64»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W64) IntT) [Var (Short «v5»)]];
                Con (SOME (Short «[]»)) []]])]);
     («const_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «const_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «const_to_display_list»); Var (Short «v1»)]])])] «const_to_display_list» -/
def const_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_66 (merge_env decProg_env_4 init_env))
    [(implode (lit "const_to_display"), implode (lit "v6"),
        ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Constcons"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstCons"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "num_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "const_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Constint")))) [ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstInt"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "int_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Conststr")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstStr"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [ast.App Strcat
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit "\""))),
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (StrLit (implode (lit "\""))),
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Constword64")))) [ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstWord64"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "word_to_display"))),
                          ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v5")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "const_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "const_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "const_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "const_to_display_list"))

/- HOL4: const_to_display_v =
  Recclosure (merge_env explorerProg_env_66 (merge_env decProg_env_4 init_env))
    [(«const_to_display»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Constcons»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstCons»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «num_to_display»); Var (Short «v2»)];
                Con (SOME (Short «::»))
                  [Con (SOME (Short «Tuple»)) [App Opapp [Var (Short «const_to_display_list»); Var (Short «v1»)]];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Constint»)) [Pvar «v3»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstInt»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «int_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Conststr»)) [Pvar «v4»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstStr»);
             Con (SOME (Short «::»))
               [Con (SOME (Short «String_1»))
                  [App Strcat
                     [Con (SOME (Short «::»))
                        [Lit (StrLit «\"»);
                         Con (SOME (Short «::»))
                           [Var (Short «v4»); Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Constword64»)) [Pvar «v5»],
          Con (SOME (Short «Item»))
            [Con (SOME (Short «None»)) []; Lit (StrLit «ConstWord64»);
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W64) IntT) [Var (Short «v5»)]];
                Con (SOME (Short «[]»)) []]])]);
     («const_to_display_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «const_to_display»); Var (Short «v2»)];
             App Opapp [Var (Short «const_to_display_list»); Var (Short «v1»)]])])] «const_to_display» -/
def const_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_66 (merge_env decProg_env_4 init_env))
    [(implode (lit "const_to_display"), implode (lit "v6"),
        ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Constcons"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstCons"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "num_to_display"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "const_to_display_list"))),
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Constint")))) [ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstInt"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "int_to_display"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Conststr")))) [ast.Pvar (implode (lit "v4"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstStr"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                        [ast.App Strcat
                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Lit (StrLit (implode (lit "\""))),
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Lit (StrLit (implode (lit "\""))),
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Constword64")))) [ast.Pvar (implode (lit "v5"))],
              ast.Con (some («namespace».Short (implode (lit "Item"))))
                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                  ast.Lit (StrLit (implode (lit "ConstWord64"))),
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "word_to_display"))),
                          ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v5")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])]),
      (implode (lit "const_to_display_list"), implode (lit "v3"),
        ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "const_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "const_to_display_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "const_to_display"))

/- HOL4: explorerProg_env_67 =
  write «const_to_display» const_to_display_v
    (write «const_to_display_list» const_to_display_list_v explorerProg_env_66) -/
def explorerProg_env_67 : sem_env v :=
  write (implode (lit "const_to_display")) const_to_display_v
    (write (implode (lit "const_to_display_list")) const_to_display_list_v explorerProg_env_66)

/- HOL4: const_part_to_display_v =
  Closure (merge_env explorerProg_env_67 (merge_env decProg_env_4 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Con_1»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Con»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «num_to_display»); Var (Short «v2»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Short «Tuple»))
                    [App Opapp
                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)]; Var (Short «v1»)]];
                  Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Int_1»)) [Pvar «v3»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Int»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «int_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Str»)) [Pvar «v4»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Str»);
            Con (SOME (Short «::»))
              [Con (SOME (Short «String_1»))
                 [App Strcat
                    [Con (SOME (Short «::»))
                       [Lit (StrLit «\"»);
                        Con (SOME (Short «::»))
                          [Var (Short «v4»); Con (SOME (Short «::»)) [Lit (StrLit «\"»); Con (SOME (Short «[]»)) []]]]]];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «W64»)) [Pvar «v5»],
         Con (SOME (Short «Item»))
           [Con (SOME (Short «None»)) []; Lit (StrLit «W64»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_to_display»); App (FromTo (WordT W64) IntT) [Var (Short «v5»)]];
               Con (SOME (Short «[]»)) []]])]) -/
def const_part_to_display_v : v :=
  Closure (merge_env explorerProg_env_67 (merge_env decProg_env_4 init_env)) (implode (lit "v6"))
    (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(ast.Pcon (some («namespace».Short (implode (lit "Con_1"))))
            [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Con"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "num_to_display"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                  Ident («namespace».Short (implode (lit "num_to_display")))],
                              Ident («namespace».Short (implode (lit "v1")))]],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (ast.Pcon (some («namespace».Short (implode (lit "Int_1")))) [ast.Pvar (implode (lit "v3"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Int"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "int_to_display"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Short (implode (lit "Str")))) [ast.Pvar (implode (lit "v4"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Str"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.App Strcat
                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.Lit (StrLit (implode (lit "\""))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Lit (StrLit (implode (lit "\""))),
                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (ast.Pcon (some («namespace».Short (implode (lit "W64")))) [ast.Pvar (implode (lit "v5"))],
          ast.Con (some («namespace».Short (implode (lit "Item"))))
            [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "W64"))),
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "word_to_display"))),
                      ast.App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v5")))]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: explorerProg_env_68 = write «const_part_to_display» const_part_to_display_v explorerProg_env_67 -/
def explorerProg_env_68 : sem_env v :=
  write (implode (lit "const_part_to_display")) const_part_to_display_v explorerProg_env_67

/- HOL4: clos_op_to_display_v =
  Closure (merge_env explorerProg_env_68 (merge_env decProg_env_4 init_env)) «v49»
    (Fun «v50»
       (Mat (Var (Short «v50»))
          [(Pcon (SOME (Short «Label»)) [Pvar «v1»],
            Con (SOME (Short «Item»))
              [Con (SOME (Short «None»)) []; Lit (StrLit «Label»);
               Con (SOME (Short «::»))
                 [Con (SOME (Short «String_1»))
                    [App Opapp
                       [App Opapp [Var (Short «attach_name»); Var (Short «v49»)];
                        Con (SOME (Short «Some»)) [Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]);
           (Pcon (SOME (Short «Ffi»)) [Pvar «v2»],
            Con (SOME (Short «Item»))
              [Con (SOME (Short «None»)) []; Lit (StrLit «FFI»);
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «string_imp»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]);
           (Pcon (SOME (Short «Intop»)) [Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Const_2»)) [Pvar «v3»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «Const»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «int_to_display»); Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Add_2»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Add»)]);
               (Pcon (SOME (Short «Sub_2»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Sub»)]);
               (Pcon (SOME (Short «Mult»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Mult»)]);
               (Pcon (SOME (Short «Div_2»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Div»)]);
               (Pcon (SOME (Short «Mod»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Mod»)]);
               (Pcon (SOME (Short «Less_2»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Less»)]);
               (Pcon (SOME (Short «Lesseq»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «LessEq»)]);
               (Pcon (SOME (Short «Greater_1»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Greater»)]);
               (Pcon (SOME (Short «Greatereq»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «GreaterEq»)]);
               (Pcon (SOME (Short «Issmallnum»)) [Pvar «v4»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «IsSmallnum»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v4»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Smallnum»)) [Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «Smalladd»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallAdd»)]);
                   (Pcon (SOME (Short «Smallsub»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallSub»)]);
                   (Pcon (SOME (Short «Smallmult»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallMult»)]);
                   (Pcon (SOME (Short «Smalldiv»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallDiv»)]);
                   (Pcon (SOME (Short «Smallmod»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallMod»)]);
                   (Pcon (SOME (Short «Smallless»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallLess»)]);
                   (Pcon (SOME (Short «Smalllesseq»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallLessEq»)]);
                   (Pcon (SOME (Short «Smallgreater»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallGreater»)]);
                   (Pcon (SOME (Short «Smallgreatereq»)) [],
                    Con (SOME (Short «String_1»)) [Lit (StrLit «SmallGreaterEq»)]);
                   (Pcon (SOME (Short «Smallequal»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SmallEqual»)])])]);
           (Pcon (SOME (Short «Wordop»)) [Pvar «v21»],
            Mat (Var (Short «v21»))
              [(Pcon (SOME (Short «Wordopw»)) [Pvar «v8»; Pvar «v7»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «WordOp»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «word_size_to_display»); Var (Short «v8»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «opw_to_display»); Var (Short «v7»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Wordshift»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «WordShift»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «word_size_to_display»); Var (Short «v11»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «shift_to_display»); Var (Short «v10»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «num_to_display»); Var (Short «v9»)]; Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Wordshiftvar»)) [Pvar «v13»; Pvar «v12»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «WordShiftVar»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «word_size_to_display»); Var (Short «v13»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «shift_to_display»); Var (Short «v12»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Wordtest»)) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «WordTest»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «word_size_to_display»); Var (Short «v15»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «test_to_display»); Var (Short «v14»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Wordfromint»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «WordFromInt»)]);
               (Pcon (SOME (Short «Wordtoint»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «WordToInt»)]);
               (Pcon (SOME (Short «Wordfromword»)) [Pvar «v16»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «WordFromWord»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Fp_cmp»)) [Pvar «v17»],App Opapp [Var (Short «fp_cmp_to_display»); Var (Short «v17»)]);
               (Pcon (SOME (Short «Fp_uop»)) [Pvar «v18»],App Opapp [Var (Short «fp_uop_to_display»); Var (Short «v18»)]);
               (Pcon (SOME (Short «Fp_bop»)) [Pvar «v19»],App Opapp [Var (Short «fp_bop_to_display»); Var (Short «v19»)]);
               (Pcon (SOME (Short «Fp_top»)) [Pvar «v20»],App Opapp [Var (Short «fp_top_to_display»); Var (Short «v20»)])]);
           (Pcon (SOME (Short «Blockop»)) [Pvar «v34»],
            Mat (Var (Short «v34»))
              [(Pcon (SOME (Short «Cons_1»)) [Pvar «v22»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «Cons»)]; Var (Short «v22»)]);
               (Pcon (SOME (Short «Elemat»)) [Pvar «v23»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «ElemAt»)]; Var (Short «v23»)]);
               (Pcon (SOME (Short «Tagleneq_1»)) [Pvar «v25»; Pvar «v24»],
                App Opapp
                  [App Opapp [Var (Short «item_with_nums»); Lit (StrLit «TagLenEq»)];
                   Con (SOME (Short «::»))
                     [Var (Short «v25»); Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Leneq_1»)) [Pvar «v26»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «LenEq»)]; Var (Short «v26»)]);
               (Pcon (SOME (Short «Tageq»)) [Pvar «v27»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «TagEq»)]; Var (Short «v27»)]);
               (Pcon (SOME (Short «Lengthblock»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «LengthBlock»)]);
               (Pcon (SOME (Short «Booltest»)) [Pvar «v28»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «BoolTest»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «test_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Boolnot»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «BoolNot»)]);
               (Pcon (SOME (Short «Boundscheckblock»)) [],
                Con (SOME (Short «String_1»)) [Lit (StrLit «BoundsCheckBlock»)]);
               (Pcon (SOME (Short «Consextend»)) [Pvar «v29»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «ConsExtend»)]; Var (Short «v29»)]);
               (Pcon (SOME (Short «Fromlist»)) [Pvar «v30»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «FromList»)]; Var (Short «v30»)]);
               (Pcon (SOME (Short «Listappend»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «ListAppend»)]);
               (Pcon (SOME (Short «Constant»)) [Pvar «v31»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «Constant»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «const_to_display»); Var (Short «v31»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Equal_2»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Equal»)]);
               (Pcon (SOME (Short «Polycompare»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «PolyCompare»)]);
               (Pcon (SOME (Short «Ptrequal»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «PtrEqual»)]);
               (Pcon (SOME (Short «Equalconst»)) [Pvar «v32»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «EqualConst»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «const_part_to_display»); Var (Short «v32»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Build»)) [Pvar «v33»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «Build»);
                   App Opapp
                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «const_part_to_display»)];
                      Var (Short «v33»)]])]);
           (Pcon (SOME (Short «Globop»)) [Pvar «v37»],
            Mat (Var (Short «v37»))
              [(Pcon (SOME (Short «Global»)) [Pvar «v35»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «Global»)]; Var (Short «v35»)]);
               (Pcon (SOME (Short «Setglobal»)) [Pvar «v36»],
                App Opapp [App Opapp [Var (Short «item_with_num»); Lit (StrLit «SetGlobal»)]; Var (Short «v36»)]);
               (Pcon (SOME (Short «Allocglobal»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «AllocGlobal»)]);
               (Pcon (SOME (Short «Globalsptr»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «GlobalsPtr»)]);
               (Pcon (SOME (Short «Setglobalsptr»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «SetGlobalsPtr»)])]);
           (Pcon (SOME (Short «Memop»)) [Pvar «v47»],
            Mat (Var (Short «v47»))
              [(Pcon (SOME (Short «Ref»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Ref»)]);
               (Pcon (SOME (Short «Update»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Update»)]);
               (Pcon (SOME (Short «El_1»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «El»)]);
               (Pcon (SOME (Short «Length»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Length»)]);
               (Pcon (SOME (Short «Lengthbyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «LengthByte»)]);
               (Pcon (SOME (Short «Refbyte»)) [Pvar «v38»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «RefByte»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v38»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Refarray»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «RefArray»)]);
               (Pcon (SOME (Short «Scanbyte»)) [Pvar «v39»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «ScanByte»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v39»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Derefbyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «DerefByte»)]);
               (Pcon (SOME (Short «Updatebyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «UpdateByte»)]);
               (Pcon (SOME (Short «Derefbit»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «DerefBit»)]);
               (Pcon (SOME (Short «Updatebit»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «UpdateBit»)]);
               (Pcon (SOME (Short «Concatbytevec»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «ConcatByteVec»)]);
               (Pcon (SOME (Short «Copyword»)) [Pvar «v40»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «CopyWord»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v40»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Copybyte»)) [Pvar «v41»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «CopyByte»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v41»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Fromlistbyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «FromListByte»)]);
               (Pcon (SOME (Short «Tolistbyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «ToListByte»)]);
               (Pcon (SOME (Short «Lengthbytevec»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «LengthByteVec»)]);
               (Pcon (SOME (Short «Derefbytevec»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «DerefByteVec»)]);
               (Pcon (SOME (Short «Stringcmp»)) [Pvar «v43»; Pvar «v42»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «StringCmp»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v43»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «opb_to_display»); Var (Short «v42»)]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Xorbyte»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «XorByte»)]);
               (Pcon (SOME (Short «Boundscheckarray»)) [],
                Con (SOME (Short «String_1»)) [Lit (StrLit «BoundsCheckArray»)]);
               (Pcon (SOME (Short «Boundscheckbit»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «BoundsCheckBit»)]);
               (Pcon (SOME (Short «Boundscheckbyte»)) [Pvar «v44»],
                Con (SOME (Short «Item»))
                  [Con (SOME (Short «None»)) []; Lit (StrLit «BoundsCheckByte»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «bool_to_display»); Var (Short «v44»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Mutcons»)) [Pvar «v46»; Pvar «v45»],
                App Opapp
                  [App Opapp [Var (Short «item_with_nums»); Lit (StrLit «MutCons»)];
                   Con (SOME (Short «::»))
                     [Var (Short «v46»); Con (SOME (Short «::»)) [Var (Short «v45»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Updatecons»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «UpdateCons»)]);
               (Pcon (SOME (Short «Finalisecons»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «FinaliseCons»)]);
               (Pcon (SOME (Short «Configgc»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «ConfigGC»)])]);
           (Pcon (SOME (Short «Install»)) [],Con (SOME (Short «String_1»)) [Lit (StrLit «Install»)]);
           (Pcon (SOME (Short «Thunkop»)) [Pvar «v48»],App Opapp [Var (Short «thunk_op_to_display»); Var (Short «v48»)])])) -/
def clos_op_to_display_v : v :=
  Closure (merge_env explorerProg_env_68 (merge_env decProg_env_4 init_env)) (implode (lit "v49"))
    (ast.Fun (implode (lit "v50"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v50"))))
        [(ast.Pcon (some («namespace».Short (implode (lit "Label")))) [ast.Pvar (implode (lit "v1"))],
            ast.Con (some («namespace».Short (implode (lit "Item"))))
              [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "Label"))),
                ast.Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "attach_name"))),
                                Ident («namespace».Short (implode (lit "v49")))],
                            ast.Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v1")))]]],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (ast.Pcon (some («namespace».Short (implode (lit "Ffi")))) [ast.Pvar (implode (lit "v2"))],
            ast.Con (some («namespace».Short (implode (lit "Item"))))
              [ast.Con (some («namespace».Short (implode (lit "None")))) [], ast.Lit (StrLit (implode (lit "FFI"))),
                ast.Con (some («namespace».Short (implode (lit "::"))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "string_imp"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (ast.Pcon (some («namespace».Short (implode (lit "Intop")))) [ast.Pvar (implode (lit "v6"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Const_2")))) [ast.Pvar (implode (lit "v3"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "Const"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "int_to_display"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Add_2")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Add")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Sub_2")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Sub")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Mult")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Mult")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Div_2")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Div")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Mod")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Mod")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Less_2")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Less")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Lesseq")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "LessEq")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Greater_1")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Greater")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Greatereq")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "GreaterEq")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Issmallnum")))) [ast.Pvar (implode (lit "v4"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "IsSmallnum"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Smallnum")))) [ast.Pvar (implode (lit "v5"))],
                  ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(ast.Pcon (some («namespace».Short (implode (lit "Smalladd")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallAdd")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallsub")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallSub")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallmult")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallMult")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smalldiv")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallDiv")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallmod")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallMod")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallless")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallLess")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smalllesseq")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallLessEq")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallgreater")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallGreater")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallgreatereq")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallGreaterEq")))]),
                      (ast.Pcon (some («namespace».Short (implode (lit "Smallequal")))) [],
                        ast.Con (some («namespace».Short (implode (lit "String_1"))))
                          [ast.Lit (StrLit (implode (lit "SmallEqual")))])])]),
          (ast.Pcon (some («namespace».Short (implode (lit "Wordop")))) [ast.Pvar (implode (lit "v21"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v21"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Wordopw"))))
                    [ast.Pvar (implode (lit "v8")), ast.Pvar (implode (lit "v7"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "WordOp"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "word_size_to_display"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "opw_to_display"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordshift"))))
                    [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "WordShift"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "word_size_to_display"))),
                              Ident («namespace».Short (implode (lit "v11")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "shift_to_display"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "num_to_display"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordshiftvar"))))
                    [ast.Pvar (implode (lit "v13")), ast.Pvar (implode (lit "v12"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "WordShiftVar"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "word_size_to_display"))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "shift_to_display"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordtest"))))
                    [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "WordTest"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "word_size_to_display"))),
                              Ident («namespace».Short (implode (lit "v15")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "test_to_display"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordfromint")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "WordFromInt")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordtoint")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "WordToInt")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Wordfromword")))) [ast.Pvar (implode (lit "v16"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "WordFromWord"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fp_cmp")))) [ast.Pvar (implode (lit "v17"))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "fp_cmp_to_display"))),
                      Ident («namespace».Short (implode (lit "v17")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fp_uop")))) [ast.Pvar (implode (lit "v18"))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "fp_uop_to_display"))),
                      Ident («namespace».Short (implode (lit "v18")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fp_bop")))) [ast.Pvar (implode (lit "v19"))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "fp_bop_to_display"))),
                      Ident («namespace».Short (implode (lit "v19")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fp_top")))) [ast.Pvar (implode (lit "v20"))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "fp_top_to_display"))),
                      Ident («namespace».Short (implode (lit "v20")))])]),
          (ast.Pcon (some («namespace».Short (implode (lit "Blockop")))) [ast.Pvar (implode (lit "v34"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v34"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Cons_1")))) [ast.Pvar (implode (lit "v22"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "Cons")))],
                      Ident («namespace».Short (implode (lit "v22")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Elemat")))) [ast.Pvar (implode (lit "v23"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "ElemAt")))],
                      Ident («namespace».Short (implode (lit "v23")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tagleneq_1"))))
                    [ast.Pvar (implode (lit "v25")), ast.Pvar (implode (lit "v24"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_nums"))),
                          ast.Lit (StrLit (implode (lit "TagLenEq")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v25"))),
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v24"))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Leneq_1")))) [ast.Pvar (implode (lit "v26"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "LenEq")))],
                      Ident («namespace».Short (implode (lit "v26")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tageq")))) [ast.Pvar (implode (lit "v27"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "TagEq")))],
                      Ident («namespace».Short (implode (lit "v27")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Lengthblock")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "LengthBlock")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Booltest")))) [ast.Pvar (implode (lit "v28"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "BoolTest"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "test_to_display"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Boolnot")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "BoolNot")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Boundscheckblock")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "BoundsCheckBlock")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Consextend")))) [ast.Pvar (implode (lit "v29"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "ConsExtend")))],
                      Ident («namespace».Short (implode (lit "v29")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fromlist")))) [ast.Pvar (implode (lit "v30"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "FromList")))],
                      Ident («namespace».Short (implode (lit "v30")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Listappend")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "ListAppend")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Constant")))) [ast.Pvar (implode (lit "v31"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "Constant"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "const_to_display"))),
                              Ident («namespace».Short (implode (lit "v31")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Equal_2")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Equal")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Polycompare")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "PolyCompare")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Ptrequal")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "PtrEqual")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Equalconst")))) [ast.Pvar (implode (lit "v32"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "EqualConst"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "const_part_to_display"))),
                              Ident («namespace».Short (implode (lit "v32")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Build")))) [ast.Pvar (implode (lit "v33"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "Build"))),
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "const_part_to_display")))],
                          Ident («namespace».Short (implode (lit "v33")))]])]),
          (ast.Pcon (some («namespace».Short (implode (lit "Globop")))) [ast.Pvar (implode (lit "v37"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v37"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Global")))) [ast.Pvar (implode (lit "v35"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "Global")))],
                      Ident («namespace».Short (implode (lit "v35")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Setglobal")))) [ast.Pvar (implode (lit "v36"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_num"))),
                          ast.Lit (StrLit (implode (lit "SetGlobal")))],
                      Ident («namespace».Short (implode (lit "v36")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Allocglobal")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "AllocGlobal")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Globalsptr")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "GlobalsPtr")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Setglobalsptr")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "SetGlobalsPtr")))])]),
          (ast.Pcon (some («namespace».Short (implode (lit "Memop")))) [ast.Pvar (implode (lit "v47"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v47"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "Ref")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Ref")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Update")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Update")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "El_1")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "El")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Length")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "Length")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Lengthbyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "LengthByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Refbyte")))) [ast.Pvar (implode (lit "v38"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "RefByte"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Refarray")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "RefArray")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Scanbyte")))) [ast.Pvar (implode (lit "v39"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "ScanByte"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v39")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Derefbyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "DerefByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Updatebyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "UpdateByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Derefbit")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "DerefBit")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Updatebit")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "UpdateBit")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Concatbytevec")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "ConcatByteVec")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Copyword")))) [ast.Pvar (implode (lit "v40"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "CopyWord"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v40")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Copybyte")))) [ast.Pvar (implode (lit "v41"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "CopyByte"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v41")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Fromlistbyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "FromListByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Tolistbyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "ToListByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Lengthbytevec")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "LengthByteVec")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Derefbytevec")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "DerefByteVec")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Stringcmp"))))
                    [ast.Pvar (implode (lit "v43")), ast.Pvar (implode (lit "v42"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "StringCmp"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v43")))],
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "opb_to_display"))),
                                  Ident («namespace».Short (implode (lit "v42")))],
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Xorbyte")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "XorByte")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Boundscheckarray")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "BoundsCheckArray")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Boundscheckbit")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "BoundsCheckBit")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Boundscheckbyte")))) [ast.Pvar (implode (lit "v44"))],
                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                      ast.Lit (StrLit (implode (lit "BoundsCheckByte"))),
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "bool_to_display"))),
                              Ident («namespace».Short (implode (lit "v44")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Mutcons"))))
                    [ast.Pvar (implode (lit "v46")), ast.Pvar (implode (lit "v45"))],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "item_with_nums"))),
                          ast.Lit (StrLit (implode (lit "MutCons")))],
                      ast.Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v46"))),
                          ast.Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v45"))),
                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (ast.Pcon (some («namespace».Short (implode (lit "Updatecons")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "UpdateCons")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Finalisecons")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "FinaliseCons")))]),
                (ast.Pcon (some («namespace».Short (implode (lit "Configgc")))) [],
                  ast.Con (some («namespace».Short (implode (lit "String_1"))))
                    [ast.Lit (StrLit (implode (lit "ConfigGC")))])]),
          (ast.Pcon (some («namespace».Short (implode (lit "Install")))) [],
            ast.Con (some («namespace».Short (implode (lit "String_1")))) [ast.Lit (StrLit (implode (lit "Install")))]),
          (ast.Pcon (some («namespace».Short (implode (lit "Thunkop")))) [ast.Pvar (implode (lit "v48"))],
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "thunk_op_to_display"))),
                Ident («namespace».Short (implode (lit "v48")))])]))

/- HOL4: explorerProg_env_69 = write «clos_op_to_display» clos_op_to_display_v explorerProg_env_68 -/
def explorerProg_env_69 : sem_env v :=
  write (implode (lit "clos_op_to_display")) clos_op_to_display_v explorerProg_env_68

/- HOL4: num_to_varn_aux_v =
  Recclosure (merge_env explorerProg_env_69 (merge_env decProg_env_4 init_env))
    [(«num_to_varn_aux»,«v1»,
      If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 26)])
        (Con (SOME (Short «::»))
           [App (FromTo IntT CharT) [App (Arith Add IntT) [Lit (IntLit 97); Var (Short «v1»)]];
            Con (SOME (Short «[]»)) []])
        (App ListAppend
           [App Opapp
              [Var (Short «num_to_varn_aux»);
               Let (SOME «k»)
                 (App (Arith Sub IntT)
                    [App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 26)]; Lit (IntLit 1)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))];
            Con (SOME (Short «::»))
              [App (FromTo IntT CharT)
                 [App (Arith Add IntT)
                    [Lit (IntLit 97); App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 26)]]];
               Con (SOME (Short «[]»)) []]]))] «num_to_varn_aux» -/
def num_to_varn_aux_v : v :=
  Recclosure (merge_env explorerProg_env_69 (merge_env decProg_env_4 init_env))
    [(implode (lit "num_to_varn_aux"), implode (lit "v1"),
        ast.If
          (ast.App (Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 26))])
          (ast.Con (some («namespace».Short (implode (lit "::"))))
            [ast.App (FromTo IntT CharT)
                [ast.App (Arith ast.Add IntT)
                    [ast.Lit (IntLit (int_of_num 97)), Ident («namespace».Short (implode (lit "v1")))]],
              ast.Con (some («namespace».Short (implode (lit "[]")))) []])
          (ast.App ListAppend
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "num_to_varn_aux"))),
                  ast.Let (some (implode (lit "k")))
                    (ast.App (Arith ast.Sub IntT)
                      [ast.App (Arith (ast.Div RoundDown) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 26))],
                        ast.Lit (IntLit (int_of_num 1))])
                    (ast.If
                      (ast.App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                      (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
              ast.Con (some («namespace».Short (implode (lit "::"))))
                [ast.App (FromTo IntT CharT)
                    [ast.App (Arith ast.Add IntT)
                        [ast.Lit (IntLit (int_of_num 97)),
                          ast.App (Arith (ast.Mod RoundDown) IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 26))]]],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []]]))]
    (implode (lit "num_to_varn_aux"))

/- HOL4: explorerProg_env_70 = write «num_to_varn_aux» num_to_varn_aux_v explorerProg_env_69 -/
def explorerProg_env_70 : sem_env v :=
  write (implode (lit "num_to_varn_aux")) num_to_varn_aux_v explorerProg_env_69

/- HOL4: num_to_varn_v =
  Closure (merge_env explorerProg_env_70 (merge_env decProg_env_4 init_env)) «v1»
    (App Implode [App Opapp [Var (Short «num_to_varn_aux»); Var (Short «v1»)]]) -/
def num_to_varn_v : v :=
  Closure (merge_env explorerProg_env_70 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Implode
      [ast.App Opapp
          [Ident («namespace».Short (implode (lit "num_to_varn_aux"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: explorerProg_env_71 = write «num_to_varn» num_to_varn_v explorerProg_env_70 -/
def explorerProg_env_71 : sem_env v := write (implode (lit "num_to_varn")) num_to_varn_v explorerProg_env_70

/- HOL4: display_num_as_varn_v =
  Closure (merge_env explorerProg_env_71 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»)) [App Opapp [Var (Short «num_to_varn»); Var (Short «v1»)]]) -/
def display_num_as_varn_v : v :=
  Closure (merge_env explorerProg_env_71 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
      [ast.App Opapp
          [Ident («namespace».Short (implode (lit "num_to_varn"))), Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: explorerProg_env_72 = write «display_num_as_varn» display_num_as_varn_v explorerProg_env_71 -/
def explorerProg_env_72 : sem_env v :=
  write (implode (lit "display_num_as_varn")) display_num_as_varn_v explorerProg_env_71

/- HOL4: explorerProg_env_73 =
  write_cons «Force» (3,TypeStamp «Force» 95 10)
    (write_cons «Tick_1» (0,TypeStamp «Tick_1» 95 9)
       (write_cons «Return_1» (1,TypeStamp «Return_1» 95 8)
          (write_cons «Raise_1» (1,TypeStamp «Raise_1» 95 7)
             (write_cons «Makespace» (2,TypeStamp «Makespace» 95 6)
                (write_cons «If_1» (3,TypeStamp «If_1» 95 5)
                   (write_cons «Seq» (2,TypeStamp «Seq» 95 4)
                      (write_cons «Assign» (4,TypeStamp «Assign» 95 3)
                         (write_cons «Call_1» (4,TypeStamp «Call_1» 95 2)
                            (write_cons «Move» (2,TypeStamp «Move» 95 1)
                               (write_cons «Skip_1» (0,TypeStamp «Skip_1» 95 0) explorerProg_env_72)))))))))) -/
def explorerProg_env_73 : sem_env v :=
  write_cons (implode (lit "Force")) (3, TypeStamp (implode (lit "Force")) 95 10)
    (write_cons (implode (lit "Tick_1")) (0, TypeStamp (implode (lit "Tick_1")) 95 9)
      (write_cons (implode (lit "Return_1")) (1, TypeStamp (implode (lit "Return_1")) 95 8)
        (write_cons (implode (lit "Raise_1")) (1, TypeStamp (implode (lit "Raise_1")) 95 7)
          (write_cons (implode (lit "Makespace")) (2, TypeStamp (implode (lit "Makespace")) 95 6)
            (write_cons (implode (lit "If_1")) (3, TypeStamp (implode (lit "If_1")) 95 5)
              (write_cons (implode (lit "Seq")) (2, TypeStamp (implode (lit "Seq")) 95 4)
                (write_cons (implode (lit "Assign")) (4, TypeStamp (implode (lit "Assign")) 95 3)
                  (write_cons (implode (lit "Call_1")) (4, TypeStamp (implode (lit "Call_1")) 95 2)
                    (write_cons (implode (lit "Move")) (2, TypeStamp (implode (lit "Move")) 95 1)
                      (write_cons (implode (lit "Skip_1")) (0, TypeStamp (implode (lit "Skip_1")) 95 0)
                        explorerProg_env_72))))))))))

/- HOL4: commas_v =
  Recclosure (merge_env explorerProg_env_73 (merge_env decProg_env_4 init_env))
    [(«commas»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Lit (StrLit «»));
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              App Opapp
                [App Opapp
                   [Var (Long «String» (Short «strcat»));
                    App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v4»)]; Lit (StrLit «,»)]];
                 App Opapp [Var (Short «commas»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])]
    «commas» -/
def commas_v : v :=
  Recclosure (merge_env explorerProg_env_73 (merge_env decProg_env_4 init_env))
    [(implode (lit "commas"), implode (lit "v5"),
        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [], ast.Lit (StrLit (implode []))),
            (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
              ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v4")))),
                  (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.App Opapp
                      [ast.App Opapp
                          [Ident
                              («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "String"))
                                        («namespace».Short (implode (lit "strcat")))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                ast.Lit (StrLit (implode (lit ",")))]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "commas"))),
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]]])])])]
    (implode (lit "commas"))

/- HOL4: explorerProg_env_74 = write «commas» commas_v explorerProg_env_73 -/
def explorerProg_env_74 : sem_env v := write (implode (lit "commas")) commas_v explorerProg_env_73

/- HOL4: spts_to_alist_add_pause_v =
  Closure (merge_env explorerProg_env_74 (merge_env decProg_env_4 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «[]»)) [],
            Con (SOME (Short «::»))
              [Con NONE [Var (Short «v5»); Con (SOME (Short «Ln»)) []]; Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v4»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [Con NONE [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v5»)]; Var (Short «v1»)];
                   Var (Short «v3»)])])])) -/
def spts_to_alist_add_pause_v : v :=
  Closure (merge_env explorerProg_env_74 (merge_env decProg_env_4 init_env)) (implode (lit "v5"))
    (ast.Fun (implode (lit "v6"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
            ast.Con (some («namespace».Short (implode (lit "::"))))
              [ast.Con none
                  [Ident («namespace».Short (implode (lit "v5"))),
                    ast.Con (some («namespace».Short (implode (lit "Ln")))) []],
                ast.Con (some («namespace».Short (implode (lit "[]")))) []]),
          (ast.Pcon (some («namespace».Short (implode (lit "::"))))
              [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.Con (some («namespace».Short (implode (lit "::"))))
                    [ast.Con none
                        [ast.App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))])])]))

/- HOL4: explorerProg_env_75 = write «spts_to_alist_add_pause» spts_to_alist_add_pause_v explorerProg_env_74 -/
def explorerProg_env_75 : sem_env v :=
  write (implode (lit "spts_to_alist_add_pause")) spts_to_alist_add_pause_v explorerProg_env_74

/- HOL4: spts_to_alist_aux_v =
  Recclosure (merge_env explorerProg_env_75 (merge_env decProg_env_4 init_env))
    [(«spts_to_alist_aux»,«v11»,
      Fun «v7»
        (Fun «v8»
           (Fun «v10»
              (Fun «v9»
                 (Fun «v6»
                    (Mat (Var (Short «v7»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Con NONE
                           [Var (Short «v11»);
                            Con NONE
                              [App ListAppend
                                 [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)];
                                  App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v9»)]];
                               Con NONE [Var (Short «v8»); Var (Short «v6»)]]]);
                        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                         Mat (Var (Short «v5»))
                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                             If (App Equality [Var (Short «v2»); Con (SOME (Short «Ln»)) []])
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «spts_to_alist_aux»);
                                                  App (Arith Add IntT) [Var (Short «v11»); Var (Short «v3»)]];
                                               Var (Short «v4»)]; Var (Short «v8»)];
                                         App Opapp
                                           [App Opapp [Var (Short «spts_to_alist_add_pause»); Var (Short «v3»)];
                                            Var (Short «v10»)]];
                                      App Opapp
                                        [App Opapp [Var (Short «spts_to_alist_add_pause»); Var (Short «v3»)];
                                         Var (Short «v9»)]]; Var (Short «v6»)])
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «spts_to_alist_aux»);
                                                  App (Arith Add IntT) [Var (Short «v11»); Var (Short «v3»)]];
                                               Var (Short «v4»)];
                                            App ListAppend
                                              [Mat (App Opapp [Var (Short «sptree_spt_center»); Var (Short «v2»)])
                                                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                                   Con (SOME (Short «::»))
                                                     [Con NONE [Var (Short «v11»); Var (Short «v1»)];
                                                      Con (SOME (Short «[]»)) []])]; Var (Short «v8»)]];
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v3»);
                                               App Opapp [Var (Short «sptree_spt_right»); Var (Short «v2»)]];
                                            Var (Short «v10»)]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [Var (Short «v3»);
                                            App Opapp [Var (Short «sptree_spt_left»); Var (Short «v2»)]];
                                         Var (Short «v9»)]];
                                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]))])]))))))]
    «spts_to_alist_aux» -/
def spts_to_alist_aux_v : v :=
  Recclosure (merge_env explorerProg_env_75 (merge_env decProg_env_4 init_env))
    [(implode (lit "spts_to_alist_aux"), implode (lit "v11"),
        ast.Fun (implode (lit "v7"))
          (ast.Fun (implode (lit "v8"))
            (ast.Fun (implode (lit "v10"))
              (ast.Fun (implode (lit "v9"))
                (ast.Fun (implode (lit "v6"))
                  (ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        ast.Con none
                          [Ident («namespace».Short (implode (lit "v11"))),
                            ast.Con none
                              [ast.App ListAppend
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "rev")))),
                                        Ident («namespace».Short (implode (lit "v9")))]],
                                ast.Con none
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    Ident («namespace».Short (implode (lit "v6")))]]]),
                      (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                          [ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4"))],
                        ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(ast.Pcon none [ast.Pvar (implode (lit "v3")), ast.Pvar (implode (lit "v2"))],
                              ast.If
                                (ast.App Equality
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    ast.Con (some («namespace».Short (implode (lit "Ln")))) []])
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "spts_to_alist_aux"))),
                                                        ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "spts_to_alist_add_pause"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "spts_to_alist_add_pause"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Ident («namespace».Short (implode (lit "v9")))]],
                                    Ident («namespace».Short (implode (lit "v6")))])
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "spts_to_alist_aux"))),
                                                        ast.App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Ident («namespace».Short (implode (lit "v3")))]],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                ast.App ListAppend
                                                  [ast.Mat
                                                      (ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_spt_center"))),
                                                          Ident («namespace».Short (implode (lit "v2")))])
                                                      [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                                                        (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                                            [ast.Pvar (implode (lit "v1"))],
                                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Con none
                                                                [Ident («namespace».Short (implode (lit "v11"))),
                                                                  Ident («namespace».Short (implode (lit "v1")))],
                                                              ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                                []])],
                                                    Ident («namespace».Short (implode (lit "v8")))]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con none
                                                  [Ident («namespace».Short (implode (lit "v3"))),
                                                    ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "sptree_spt_right"))),
                                                        Ident («namespace».Short (implode (lit "v2")))]],
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con none
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_spt_left"))),
                                                    Ident («namespace».Short (implode (lit "v2")))]],
                                            Ident («namespace».Short (implode (lit "v9")))]],
                                    ast.App (Test (Compare Leq) IntT)
                                      [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]))])]))))))]
    (implode (lit "spts_to_alist_aux"))

/- HOL4: explorerProg_env_76 = write «spts_to_alist_aux» spts_to_alist_aux_v explorerProg_env_75 -/
def explorerProg_env_76 : sem_env v :=
  write (implode (lit "spts_to_alist_aux")) spts_to_alist_aux_v explorerProg_env_75

/- HOL4: spts_to_alist_v =
  Recclosure (merge_env explorerProg_env_76 (merge_env decProg_env_4 init_env))
    [(«spts_to_alist»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Let (SOME «v7»)
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «spts_to_alist_aux»); Var (Short «v10»)]; Var (Short «v8»)];
                           Var (Short «v9»)]; Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []];
                  App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
              (Mat (Var (Short «v7»))
                 [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                   Mat (Var (Short «v5»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           If (Var (Short «v1»))
                             (App Opapp
                                [App Opapp [App Opapp [Var (Short «spts_to_alist»); Var (Short «v6»)]; Var (Short «v4»)];
                                 Var (Short «v2»)]) (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)]))])])]))))]
    «spts_to_alist» -/
def spts_to_alist_v : v :=
  Recclosure (merge_env explorerProg_env_76 (merge_env decProg_env_4 init_env))
    [(implode (lit "spts_to_alist"), implode (lit "v10"),
        ast.Fun (implode (lit "v8"))
          (ast.Fun (implode (lit "v9"))
            (ast.Let (some (implode (lit "v7")))
              (ast.App Opapp
                [ast.App Opapp
                    [ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "spts_to_alist_aux"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v9")))],
                          ast.Con (some («namespace».Short (implode (lit "[]")))) []],
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []],
                  ast.App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]])
              (ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                                ast.If (Ident («namespace».Short (implode (lit "v1"))))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "spts_to_alist"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v2")))])
                                  (ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "rev")))),
                                      Ident («namespace».Short (implode (lit "v2")))]))])])]))))]
    (implode (lit "spts_to_alist"))

/- HOL4: explorerProg_env_77 = write «spts_to_alist» spts_to_alist_v explorerProg_env_76 -/
def explorerProg_env_77 : sem_env v :=
  write (implode (lit "spts_to_alist")) spts_to_alist_v explorerProg_env_76

/- HOL4: tosortedalist_v =
  Closure (merge_env explorerProg_env_77 (merge_env decProg_env_4 init_env)) «v1»
    (App Opapp
       [App Opapp
          [App Opapp [Var (Short «spts_to_alist»); Lit (IntLit 0)];
           Con (SOME (Short «::»)) [Con NONE [Lit (IntLit 1); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]];
        Con (SOME (Short «[]»)) []]) -/
def tosortedalist_v : v :=
  Closure (merge_env explorerProg_env_77 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [ast.App Opapp [Ident («namespace».Short (implode (lit "spts_to_alist"))), ast.Lit (IntLit (int_of_num 0))],
            ast.Con (some («namespace».Short (implode (lit "::"))))
              [ast.Con none [ast.Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))],
                ast.Con (some («namespace».Short (implode (lit "[]")))) []]],
        ast.Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: explorerProg_env_78 = write «tosortedalist» tosortedalist_v explorerProg_env_77 -/
def explorerProg_env_78 : sem_env v :=
  write (implode (lit "tosortedalist")) tosortedalist_v explorerProg_env_77

/- HOL4: num_set_to_display_v =
  Closure (merge_env explorerProg_env_78 (merge_env decProg_env_4 init_env)) «v1»
    (Con (SOME (Short «String_1»))
       [App Strcat
          [Con (SOME (Short «::»))
             [Lit (StrLit «{»);
              Con (SOME (Short «::»))
                [App Opapp
                   [Var (Short «commas»);
                    App Opapp
                      [App Opapp [Var (Long «List» (Short «map»)); Var (Long «Int» (Short «toString»))];
                       App Opapp
                         [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                          App Opapp [Var (Short «tosortedalist»); Var (Short «v1»)]]]];
                 Con (SOME (Short «::»)) [Lit (StrLit «}»); Con (SOME (Short «[]»)) []]]]]]) -/
def num_set_to_display_v : v :=
  Closure (merge_env explorerProg_env_78 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Con (some («namespace».Short (implode (lit "String_1"))))
      [ast.App Strcat
          [ast.Con (some («namespace».Short (implode (lit "::"))))
              [ast.Lit (StrLit (implode (lit "{"))),
                ast.Con (some («namespace».Short (implode (lit "::"))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "commas"))),
                        ast.App Opapp
                          [ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident
                                  («namespace».Long (implode (lit "Int"))
                                    («namespace».Short (implode (lit "toString"))))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "fst")))],
                                ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "tosortedalist"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]]],
                    ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.Lit (StrLit (implode (lit "}"))),
                        ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]])

/- HOL4: explorerProg_env_79 = write «num_set_to_display» num_set_to_display_v explorerProg_env_78 -/
def explorerProg_env_79 : sem_env v :=
  write (implode (lit "num_set_to_display")) num_set_to_display_v explorerProg_env_78

/- HOL4: data_seqs_v =
  Recclosure (merge_env explorerProg_env_79 (merge_env decProg_env_4 init_env))
    [(«data_seqs»,«v23»,
      Mat (Var (Short «v23»))
        [(Pcon (SOME (Short «Skip_1»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Call_1»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Assign»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Seq»)) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Short «Append»))
            [App Opapp [Var (Short «data_seqs»); Var (Short «v12»)];
             App Opapp [Var (Short «data_seqs»); Var (Short «v11»)]]);
         (Pcon (SOME (Short «If_1»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Makespace»)) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Raise_1»)) [Pvar «v18»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Return_1»)) [Pvar «v19»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Tick_1»)) [],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Force»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
          Con (SOME (Short «List»)) [Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]])])]
    «data_seqs» -/
def data_seqs_v : v :=
  Recclosure (merge_env explorerProg_env_79 (merge_env decProg_env_4 init_env))
    [(implode (lit "data_seqs"), implode (lit "v23"),
        ast.Mat (Ident («namespace».Short (implode (lit "v23"))))
          [(ast.Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Move"))))
                [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Call_1"))))
                [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5")), ast.Pvar (implode (lit "v4")),
                  ast.Pvar (implode (lit "v3"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Assign"))))
                [ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")), ast.Pvar (implode (lit "v8")),
                  ast.Pvar (implode (lit "v7"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Seq"))))
                [ast.Pvar (implode (lit "v12")), ast.Pvar (implode (lit "v11"))],
              ast.Con (some («namespace».Short (implode (lit "Append"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "data_seqs"))),
                      Ident («namespace».Short (implode (lit "v12")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "data_seqs"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (ast.Pcon (some («namespace».Short (implode (lit "If_1"))))
                [ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")), ast.Pvar (implode (lit "v13"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Makespace"))))
                [ast.Pvar (implode (lit "v17")), ast.Pvar (implode (lit "v16"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Raise_1")))) [ast.Pvar (implode (lit "v18"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Return_1")))) [ast.Pvar (implode (lit "v19"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Tick_1")))) [],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (ast.Pcon (some («namespace».Short (implode (lit "Force"))))
                [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20"))],
              ast.Con (some («namespace».Short (implode (lit "List"))))
                [ast.Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v23"))),
                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])])]
    (implode (lit "data_seqs"))

/- HOL4: explorerProg_env_80 = write «data_seqs» data_seqs_v explorerProg_env_79 -/
def explorerProg_env_80 : sem_env v := write (implode (lit "data_seqs")) data_seqs_v explorerProg_env_79

/- HOL4: separate_lines_v =
  Closure (merge_env explorerProg_env_80 (merge_env decProg_env_4 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «List_1»))
          [Con (SOME (Short «::»)) [Con (SOME (Short «String_1»)) [Var (Short «v1»)]; Var (Short «v2»)]])) -/
def separate_lines_v : v :=
  Closure (merge_env explorerProg_env_80 (merge_env decProg_env_4 init_env)) (implode (lit "v1"))
    (ast.Fun (implode (lit "v2"))
      (ast.Con (some («namespace».Short (implode (lit "List_1"))))
        [ast.Con (some («namespace».Short (implode (lit "::"))))
            [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                [Ident («namespace».Short (implode (lit "v1")))],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: explorerProg_env_81 = write «separate_lines» separate_lines_v explorerProg_env_80 -/
def explorerProg_env_81 : sem_env v :=
  write (implode (lit "separate_lines")) separate_lines_v explorerProg_env_80

/- HOL4: data_prog_to_display_list_v =
  Recclosure (merge_env explorerProg_env_81 (merge_env decProg_env_4 init_env))
    [(«data_prog_to_display»,«v31»,
      Fun «v32»
        (Fun «v33»
           (If (App (Test Equal IntT) [Var (Short «v31»); Lit (IntLit 0)])
              (App Opapp [Var (Short «empty_item»); Lit (StrLit «...»)])
              (Mat (Var (Short «v33»))
                 [(Pcon (SOME (Short «Skip_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «Tuple»))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v2»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»)) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «num_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                   Mat (Var (Short «v8»))
                     [(Pcon (SOME (Short «None»)) [],
                       Con (SOME (Short «Item»))
                         [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                          Con (SOME (Short «::»))
                            [Mat (Var (Short «v11»))
                               [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 Con (SOME (Short «Item»))
                                   [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «Tuple»))
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Short «Tuple»))
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                                   App Opapp [Var (Short «fst»); Var (Short «v3»)]]];
                                             Con (SOME (Short «::»))
                                               [App Opapp
                                                  [Var (Short «num_set_to_display»);
                                                   App Opapp [Var (Short «snd»); Var (Short «v3»)]];
                                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «String_1»))
                                  [App Opapp
                                     [App Opapp [Var (Short «attach_name»); Var (Short «v32»)]; Var (Short «v10»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)];
                                      Con (SOME (Short «[]»)) []]]]]]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                       Mat (Var (Short «v7»))
                         [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                           Con (SOME (Short «Item»))
                             [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                              Con (SOME (Short «::»))
                                [Mat (Var (Short «v11»))
                                   [(Pcon (SOME (Short «None»)) [],
                                     App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                    (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                     Con (SOME (Short «Item»))
                                       [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Short «Tuple»))
                                             [Con (SOME (Short «::»))
                                                [Con (SOME (Short «Tuple»))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                                       App Opapp [Var (Short «fst»); Var (Short «v4»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Short «num_set_to_display»);
                                                       App Opapp [Var (Short «snd»); Var (Short «v4»)]];
                                                    Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Short «String_1»))
                                      [App Opapp
                                         [App Opapp [Var (Short «attach_name»); Var (Short «v32»)]; Var (Short «v10»)]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «Tuple»))
                                         [App Opapp
                                            [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                             Var (Short «v9»)]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Item»))
                                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Short «Tuple»))
                                                  [Con (SOME (Short «::»))
                                                     [App Opapp [Var (Short «num_to_display»); Var (Short «v6»)];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_prog_to_display»);
                                                                  Let (SOME «k»)
                                                                    (App (Arith Sub IntT)
                                                                       [Var (Short «v31»); Lit (IntLit 1)])
                                                                    (If
                                                                       (App (Test (Compare Lt) IntT)
                                                                          [Var (Short «k»); Lit (IntLit 0)])
                                                                       (Lit (IntLit 0)) (Var (Short «k»)))];
                                                               Var (Short «v32»)]; Var (Short «v5»)];
                                                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                                          Con (SOME (Short «[]»)) []]]]]])])]);
                  (Pcon (SOME (Short «Assign»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                   Con (SOME (Short «Tuple»))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v16»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»)) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v32»)]; Var (Short «v15»)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Tuple»))
                                    [App Opapp
                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                        Var (Short «v14»)]];
                                  Con (SOME (Short «::»))
                                    [Mat (Var (Short «v13»))
                                       [(Pcon (SOME (Short «None»)) [],
                                         App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                         Con (SOME (Short «Item»))
                                           [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                            Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «num_set_to_display»); Var (Short «v12»)];
                                               Con (SOME (Short «[]»)) []]])]; Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Seq»)) [Pvar «v19»; Pvar «v18»],
                   Let (SOME «v17»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «data_seqs»); Var (Short «v19»)];
                            App Opapp [Var (Short «data_seqs»); Var (Short «v18»)]]])
                     (App Opapp
                        [App Opapp [Var (Short «separate_lines»); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «data_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)]; Var (Short «v17»)]]));
                  (Pcon (SOME (Short «If_1»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v22»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «data_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)]; Var (Short «v21»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «data_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)];
                                  Var (Short «v20»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Makespace»)) [Pvar «v24»; Pvar «v23»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «make_space»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v24»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «num_set_to_display»); Var (Short «v23»)]; Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Raise_1»)) [Pvar «v25»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v26»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tuple»))
                           [App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                               Var (Short «v26»)]]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Tick_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Force»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v30»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [Con (SOME (Short «::»))
                                        [App Opapp
                                           [Var (Short «num_to_display»);
                                            App Opapp [Var (Short «fst»); Var (Short «v27»)]];
                                         Con (SOME (Short «::»))
                                           [App Opapp
                                              [Var (Short «num_set_to_display»);
                                               App Opapp [Var (Short «snd»); Var (Short «v27»)]];
                                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «num_to_display»); Var (Short «v29»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «num_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]]])]))));
     («data_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «data_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «data_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])))]
    «data_prog_to_display_list» -/
def data_prog_to_display_list_v : v :=
  Recclosure (merge_env explorerProg_env_81 (merge_env decProg_env_4 init_env))
    [(implode (lit "data_prog_to_display"), implode (lit "v31"),
        ast.Fun (implode (lit "v32"))
          (ast.Fun (implode (lit "v33"))
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v31"))), ast.Lit (IntLit (int_of_num 0))])
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "...")))])
              (ast.Mat (Ident («namespace».Short (implode (lit "v33"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "empty_item"))),
                        ast.Lit (StrLit (implode (lit "skip")))]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Move"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit ":=")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "num_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")),
                        ast.Pvar (implode (lit "v8"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                          ast.Con (some («namespace».Short (implode (lit "Item"))))
                            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                              ast.Lit (StrLit (implode (lit "call"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
                                    [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "empty_item"))),
                                            ast.Lit (StrLit (implode (lit "none")))]),
                                      (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [ast.Pvar (implode (lit "v3"))],
                                        ast.Con (some («namespace».Short (implode (lit "Item"))))
                                          [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                            ast.Lit (StrLit (implode (lit "some"))),
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "num_to_display")))],
                                                                ast.App Opapp
                                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]]],
                                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "num_set_to_display"))),
                                                                ast.App Opapp
                                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]],
                                                            ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "attach_name"))),
                                                  Ident («namespace».Short (implode (lit "v32")))],
                                              Ident («namespace».Short (implode (lit "v10")))]],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Ident («namespace».Short (implode (lit "num_to_display")))],
                                                  Ident («namespace».Short (implode (lit "v9")))]],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "empty_item"))),
                                                  ast.Lit (StrLit (implode (lit "none")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                        (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v7"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "call"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
                                          [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "empty_item"))),
                                                  ast.Lit (StrLit (implode (lit "none")))]),
                                            (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [ast.Pvar (implode (lit "v4"))],
                                              ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                  ast.Lit (StrLit (implode (lit "some"))),
                                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                                [ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "map")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))],
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "fst"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]]],
                                                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "num_set_to_display"))),
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "snd"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]],
                                                                  ast.Con
                                                                    (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "attach_name"))),
                                                        Ident («namespace».Short (implode (lit "v32")))],
                                                    Ident («namespace».Short (implode (lit "v10")))]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "num_to_display")))],
                                                        Ident («namespace».Short (implode (lit "v9")))]],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                        ast.Lit (StrLit (implode (lit "some"))),
                                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                              [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display"))),
                                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                                    ast.Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_prog_to_display"))),
                                                                                    ast.Let (some (implode (lit "k")))
                                                                                      (ast.App (Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v31"))),
                                                                                          ast.Lit
                                                                                            (IntLit (int_of_num 1))])
                                                                                      (ast.If
                                                                                        (ast.App
                                                                                          (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            ast.Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (ast.Lit
                                                                                          (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v32")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v5")))],
                                                                        ast.Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]],
                                                    ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]]]])])]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")),
                        ast.Pvar (implode (lit "v13"))],
                    ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit ":=")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Ident («namespace».Short (implode (lit "num_to_display")))],
                                                Ident («namespace».Short (implode (lit "v14")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Mat (Ident («namespace».Short (implode (lit "v13"))))
                                              [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "empty_item"))),
                                                      ast.Lit (StrLit (implode (lit "none")))]),
                                                (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [ast.Pvar (implode (lit "v12"))],
                                                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                      ast.Lit (StrLit (implode (lit "some"))),
                                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "num_set_to_display"))),
                                                              Ident («namespace».Short (implode (lit "v12")))],
                                                          ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]])],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Seq"))))
                      [ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18"))],
                    ast.Let (some (implode (lit "v17")))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          ast.Con (some («namespace».Short (implode (lit "Append"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "data_seqs"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "data_seqs"))),
                                  Ident («namespace».Short (implode (lit "v18")))]]])
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "separate_lines"))),
                              ast.Lit (StrLit (implode (lit "seq")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "data_prog_to_display_list"))),
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v31"))),
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v32")))],
                              Ident («namespace».Short (implode (lit "v17")))]])),
                  (ast.Pcon (some («namespace».Short (implode (lit "If_1"))))
                      [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "if"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v31"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v32")))],
                                    Ident («namespace».Short (implode (lit "v21")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                                ast.Let (some (implode (lit "k")))
                                                  (ast.App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v31"))),
                                                      ast.Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (ast.App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        ast.Lit (IntLit (int_of_num 0))])
                                                    (ast.Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Ident («namespace».Short (implode (lit "v20")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Makespace"))))
                      [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "make_space"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v24")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "num_set_to_display"))),
                                    Ident («namespace».Short (implode (lit "v23")))],
                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Raise_1")))) [ast.Pvar (implode (lit "v25"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "raise"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v25")))],
                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Return_1")))) [ast.Pvar (implode (lit "v26"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "return"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                    Ident («namespace».Short (implode (lit "v26")))]],
                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Tick_1")))) [],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "empty_item"))),
                        ast.Lit (StrLit (implode (lit "tick")))]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Force"))))
                      [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "force"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Mat (Ident («namespace».Short (implode (lit "v30"))))
                              [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "empty_item"))),
                                      ast.Lit (StrLit (implode (lit "none")))]),
                                (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Pvar (implode (lit "v27"))],
                                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                      ast.Lit (StrLit (implode (lit "some"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                      ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "fst"))),
                                                          Ident («namespace».Short (implode (lit "v27")))]],
                                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "num_set_to_display"))),
                                                          ast.App Opapp
                                                            [Ident («namespace».Short (implode (lit "snd"))),
                                                              Ident («namespace».Short (implode (lit "v27")))]],
                                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "num_to_display"))),
                                    Ident («namespace».Short (implode (lit "v29")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "num_to_display"))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))),
      (implode (lit "data_prog_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.If
                    (ast.App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), ast.Lit (IntLit (int_of_num 0))])
                    (ast.Con (some («namespace».Short (implode (lit "[]")))) [])
                    (ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                    ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          ast.Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "data_prog_to_display_list"))),
                                    ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          ast.Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))])))]
    (implode (lit "data_prog_to_display_list"))

/- HOL4: data_prog_to_display_v =
  Recclosure (merge_env explorerProg_env_81 (merge_env decProg_env_4 init_env))
    [(«data_prog_to_display»,«v31»,
      Fun «v32»
        (Fun «v33»
           (If (App (Test Equal IntT) [Var (Short «v31»); Lit (IntLit 0)])
              (App Opapp [Var (Short «empty_item»); Lit (StrLit «...»)])
              (Mat (Var (Short «v33»))
                 [(Pcon (SOME (Short «Skip_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «skip»)]);
                  (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «Tuple»))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v2»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»)) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «num_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Call_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                   Mat (Var (Short «v8»))
                     [(Pcon (SOME (Short «None»)) [],
                       Con (SOME (Short «Item»))
                         [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                          Con (SOME (Short «::»))
                            [Mat (Var (Short «v11»))
                               [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                 Con (SOME (Short «Item»))
                                   [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «Tuple»))
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Short «Tuple»))
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                                   App Opapp [Var (Short «fst»); Var (Short «v3»)]]];
                                             Con (SOME (Short «::»))
                                               [App Opapp
                                                  [Var (Short «num_set_to_display»);
                                                   App Opapp [Var (Short «snd»); Var (Short «v3»)]];
                                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «String_1»))
                                  [App Opapp
                                     [App Opapp [Var (Short «attach_name»); Var (Short «v32»)]; Var (Short «v10»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [App Opapp
                                        [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                         Var (Short «v9»)]];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)];
                                      Con (SOME (Short «[]»)) []]]]]]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                       Mat (Var (Short «v7»))
                         [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                           Con (SOME (Short «Item»))
                             [Con (SOME (Short «None»)) []; Lit (StrLit «call»);
                              Con (SOME (Short «::»))
                                [Mat (Var (Short «v11»))
                                   [(Pcon (SOME (Short «None»)) [],
                                     App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                    (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                                     Con (SOME (Short «Item»))
                                       [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Short «Tuple»))
                                             [Con (SOME (Short «::»))
                                                [Con (SOME (Short «Tuple»))
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                                       App Opapp [Var (Short «fst»); Var (Short «v4»)]]];
                                                 Con (SOME (Short «::»))
                                                   [App Opapp
                                                      [Var (Short «num_set_to_display»);
                                                       App Opapp [Var (Short «snd»); Var (Short «v4»)]];
                                                    Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Short «String_1»))
                                      [App Opapp
                                         [App Opapp [Var (Short «attach_name»); Var (Short «v32»)]; Var (Short «v10»)]];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «Tuple»))
                                         [App Opapp
                                            [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                             Var (Short «v9»)]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Item»))
                                            [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Short «Tuple»))
                                                  [Con (SOME (Short «::»))
                                                     [App Opapp [Var (Short «num_to_display»); Var (Short «v6»)];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «data_prog_to_display»);
                                                                  Let (SOME «k»)
                                                                    (App (Arith Sub IntT)
                                                                       [Var (Short «v31»); Lit (IntLit 1)])
                                                                    (If
                                                                       (App (Test (Compare Lt) IntT)
                                                                          [Var (Short «k»); Lit (IntLit 0)])
                                                                       (Lit (IntLit 0)) (Var (Short «k»)))];
                                                               Var (Short «v32»)]; Var (Short «v5»)];
                                                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                                          Con (SOME (Short «[]»)) []]]]]])])]);
                  (Pcon (SOME (Short «Assign»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                   Con (SOME (Short «Tuple»))
                     [Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v16»)];
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «String_1»)) [Lit (StrLit «:=»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp [Var (Short «clos_op_to_display»); Var (Short «v32»)]; Var (Short «v15»)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Short «Tuple»))
                                    [App Opapp
                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                                        Var (Short «v14»)]];
                                  Con (SOME (Short «::»))
                                    [Mat (Var (Short «v13»))
                                       [(Pcon (SOME (Short «None»)) [],
                                         App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v12»],
                                         Con (SOME (Short «Item»))
                                           [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                            Con (SOME (Short «::»))
                                              [App Opapp [Var (Short «num_set_to_display»); Var (Short «v12»)];
                                               Con (SOME (Short «[]»)) []]])]; Con (SOME (Short «[]»)) []]]]]]]);
                  (Pcon (SOME (Short «Seq»)) [Pvar «v19»; Pvar «v18»],
                   Let (SOME «v17»)
                     (App Opapp
                        [Var (Short «append»);
                         Con (SOME (Short «Append»))
                           [App Opapp [Var (Short «data_seqs»); Var (Short «v19»)];
                            App Opapp [Var (Short «data_seqs»); Var (Short «v18»)]]])
                     (App Opapp
                        [App Opapp [Var (Short «separate_lines»); Lit (StrLit «seq»)];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «data_prog_to_display_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)]; Var (Short «v17»)]]));
                  (Pcon (SOME (Short «If_1»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «if»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v22»)];
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «data_prog_to_display»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)]; Var (Short «v21»)];
                            Con (SOME (Short «::»))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «data_prog_to_display»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v31»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v32»)];
                                  Var (Short «v20»)]; Con (SOME (Short «[]»)) []]]]]);
                  (Pcon (SOME (Short «Makespace»)) [Pvar «v24»; Pvar «v23»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «make_space»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v24»)];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «num_set_to_display»); Var (Short «v23»)]; Con (SOME (Short «[]»)) []]]]);
                  (Pcon (SOME (Short «Raise_1»)) [Pvar «v25»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «raise»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «num_to_display»); Var (Short «v25»)]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Return_1»)) [Pvar «v26»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «return»);
                      Con (SOME (Short «::»))
                        [Con (SOME (Short «Tuple»))
                           [App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «num_to_display»)];
                               Var (Short «v26»)]]; Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «Tick_1»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «tick»)]);
                  (Pcon (SOME (Short «Force»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
                   Con (SOME (Short «Item»))
                     [Con (SOME (Short «None»)) []; Lit (StrLit «force»);
                      Con (SOME (Short «::»))
                        [Mat (Var (Short «v30»))
                           [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «empty_item»); Lit (StrLit «none»)]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v27»],
                             Con (SOME (Short «Item»))
                               [Con (SOME (Short «None»)) []; Lit (StrLit «some»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Tuple»))
                                     [Con (SOME (Short «::»))
                                        [App Opapp
                                           [Var (Short «num_to_display»);
                                            App Opapp [Var (Short «fst»); Var (Short «v27»)]];
                                         Con (SOME (Short «::»))
                                           [App Opapp
                                              [Var (Short «num_set_to_display»);
                                               App Opapp [Var (Short «snd»); Var (Short «v27»)]];
                                            Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])];
                         Con (SOME (Short «::»))
                           [App Opapp [Var (Short «num_to_display»); Var (Short «v29»)];
                            Con (SOME (Short «::»))
                              [App Opapp [Var (Short «num_to_display»); Var (Short «v28»)]; Con (SOME (Short «[]»)) []]]]])]))));
     («data_prog_to_display_list»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
                  (Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «data_prog_to_display»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «data_prog_to_display_list»);
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Var (Short «v4»)]; Var (Short «v1»)]]))])))]
    «data_prog_to_display» -/
def data_prog_to_display_v : v :=
  Recclosure (merge_env explorerProg_env_81 (merge_env decProg_env_4 init_env))
    [(implode (lit "data_prog_to_display"), implode (lit "v31"),
        ast.Fun (implode (lit "v32"))
          (ast.Fun (implode (lit "v33"))
            (ast.If
              (ast.App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v31"))), ast.Lit (IntLit (int_of_num 0))])
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "empty_item"))), ast.Lit (StrLit (implode (lit "...")))])
              (ast.Mat (Ident («namespace».Short (implode (lit "v33"))))
                [(ast.Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "empty_item"))),
                        ast.Lit (StrLit (implode (lit "skip")))]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Move"))))
                      [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                    ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit ":=")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "num_to_display"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Call_1"))))
                      [ast.Pvar (implode (lit "v11")), ast.Pvar (implode (lit "v10")), ast.Pvar (implode (lit "v9")),
                        ast.Pvar (implode (lit "v8"))],
                    ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                          ast.Con (some («namespace».Short (implode (lit "Item"))))
                            [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                              ast.Lit (StrLit (implode (lit "call"))),
                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                [ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
                                    [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "empty_item"))),
                                            ast.Lit (StrLit (implode (lit "none")))]),
                                      (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [ast.Pvar (implode (lit "v3"))],
                                        ast.Con (some («namespace».Short (implode (lit "Item"))))
                                          [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                            ast.Lit (StrLit (implode (lit "some"))),
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                          [ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "num_to_display")))],
                                                                ast.App Opapp
                                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]]],
                                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "num_set_to_display"))),
                                                                ast.App Opapp
                                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                                    Ident («namespace».Short (implode (lit "v3")))]],
                                                            ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]]],
                                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                    [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "attach_name"))),
                                                  Ident («namespace».Short (implode (lit "v32")))],
                                              Ident («namespace».Short (implode (lit "v10")))]],
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Ident («namespace».Short (implode (lit "num_to_display")))],
                                                  Ident («namespace».Short (implode (lit "v9")))]],
                                          ast.Con (some («namespace».Short (implode (lit "::"))))
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "empty_item"))),
                                                  ast.Lit (StrLit (implode (lit "none")))],
                                              ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                        (ast.Pcon (some («namespace».Short (implode (lit "Some")))) [ast.Pvar (implode (lit "v7"))],
                          ast.Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
                                ast.Con (some («namespace».Short (implode (lit "Item"))))
                                  [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                    ast.Lit (StrLit (implode (lit "call"))),
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Mat (Ident («namespace».Short (implode (lit "v11"))))
                                          [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "empty_item"))),
                                                  ast.Lit (StrLit (implode (lit "none")))]),
                                            (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [ast.Pvar (implode (lit "v4"))],
                                              ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                  ast.Lit (StrLit (implode (lit "some"))),
                                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                        [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                            [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                                [ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "map")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "num_to_display")))],
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "fst"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]]],
                                                              ast.Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "num_set_to_display"))),
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "snd"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]],
                                                                  ast.Con
                                                                    (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "attach_name"))),
                                                        Ident («namespace».Short (implode (lit "v32")))],
                                                    Ident («namespace».Short (implode (lit "v10")))]],
                                            ast.Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident («namespace».Short (implode (lit "num_to_display")))],
                                                        Ident («namespace».Short (implode (lit "v9")))]],
                                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                                  [ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                        ast.Lit (StrLit (implode (lit "some"))),
                                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                                              [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "num_to_display"))),
                                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                                    ast.Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [ast.App Opapp
                                                                          [ast.App Opapp
                                                                              [ast.App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_prog_to_display"))),
                                                                                    ast.Let (some (implode (lit "k")))
                                                                                      (ast.App (Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v31"))),
                                                                                          ast.Lit
                                                                                            (IntLit (int_of_num 1))])
                                                                                      (ast.If
                                                                                        (ast.App
                                                                                          (Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            ast.Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (ast.Lit
                                                                                          (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v32")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v5")))],
                                                                        ast.Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                              []]],
                                                    ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]]]])])]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Assign"))))
                      [ast.Pvar (implode (lit "v16")), ast.Pvar (implode (lit "v15")), ast.Pvar (implode (lit "v14")),
                        ast.Pvar (implode (lit "v13"))],
                    ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                      [ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit ":=")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_op_to_display"))),
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Ident («namespace».Short (implode (lit "num_to_display")))],
                                                Ident («namespace».Short (implode (lit "v14")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.Mat (Ident («namespace».Short (implode (lit "v13"))))
                                              [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "empty_item"))),
                                                      ast.Lit (StrLit (implode (lit "none")))]),
                                                (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [ast.Pvar (implode (lit "v12"))],
                                                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                                                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                                      ast.Lit (StrLit (implode (lit "some"))),
                                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "num_set_to_display"))),
                                                              Ident («namespace».Short (implode (lit "v12")))],
                                                          ast.Con (some («namespace».Short (implode (lit "[]"))))
                                                            []]])],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Seq"))))
                      [ast.Pvar (implode (lit "v19")), ast.Pvar (implode (lit "v18"))],
                    ast.Let (some (implode (lit "v17")))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "append"))),
                          ast.Con (some («namespace».Short (implode (lit "Append"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "data_seqs"))),
                                  Ident («namespace».Short (implode (lit "v19")))],
                              ast.App Opapp
                                [Ident («namespace».Short (implode (lit "data_seqs"))),
                                  Ident («namespace».Short (implode (lit "v18")))]]])
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "separate_lines"))),
                              ast.Lit (StrLit (implode (lit "seq")))],
                          ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "data_prog_to_display_list"))),
                                      ast.Let (some (implode (lit "k")))
                                        (ast.App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v31"))),
                                            ast.Lit (IntLit (int_of_num 1))])
                                        (ast.If
                                          (ast.App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              ast.Lit (IntLit (int_of_num 0))])
                                          (ast.Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v32")))],
                              Ident («namespace».Short (implode (lit "v17")))]])),
                  (ast.Pcon (some («namespace».Short (implode (lit "If_1"))))
                      [ast.Pvar (implode (lit "v22")), ast.Pvar (implode (lit "v21")), ast.Pvar (implode (lit "v20"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "if"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                            ast.Let (some (implode (lit "k")))
                                              (ast.App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v31"))),
                                                  ast.Lit (IntLit (int_of_num 1))])
                                              (ast.If
                                                (ast.App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v32")))],
                                    Ident («namespace».Short (implode (lit "v21")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                                ast.Let (some (implode (lit "k")))
                                                  (ast.App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v31"))),
                                                      ast.Lit (IntLit (int_of_num 1))])
                                                  (ast.If
                                                    (ast.App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        ast.Lit (IntLit (int_of_num 0))])
                                                    (ast.Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v32")))],
                                        Ident («namespace».Short (implode (lit "v20")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Makespace"))))
                      [ast.Pvar (implode (lit "v24")), ast.Pvar (implode (lit "v23"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "make_space"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v24")))],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "num_set_to_display"))),
                                    Ident («namespace».Short (implode (lit "v23")))],
                                ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Raise_1")))) [ast.Pvar (implode (lit "v25"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "raise"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "num_to_display"))),
                                Ident («namespace».Short (implode (lit "v25")))],
                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Return_1")))) [ast.Pvar (implode (lit "v26"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "return"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "num_to_display")))],
                                    Ident («namespace».Short (implode (lit "v26")))]],
                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Tick_1")))) [],
                    ast.App Opapp
                      [Ident («namespace».Short (implode (lit "empty_item"))),
                        ast.Lit (StrLit (implode (lit "tick")))]),
                  (ast.Pcon (some («namespace».Short (implode (lit "Force"))))
                      [ast.Pvar (implode (lit "v30")), ast.Pvar (implode (lit "v29")), ast.Pvar (implode (lit "v28"))],
                    ast.Con (some («namespace».Short (implode (lit "Item"))))
                      [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                        ast.Lit (StrLit (implode (lit "force"))),
                        ast.Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Mat (Ident («namespace».Short (implode (lit "v30"))))
                              [(ast.Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "empty_item"))),
                                      ast.Lit (StrLit (implode (lit "none")))]),
                                (ast.Pcon (some («namespace».Short (implode (lit "Some"))))
                                    [ast.Pvar (implode (lit "v27"))],
                                  ast.Con (some («namespace».Short (implode (lit "Item"))))
                                    [ast.Con (some («namespace».Short (implode (lit "None")))) [],
                                      ast.Lit (StrLit (implode (lit "some"))),
                                      ast.Con (some («namespace».Short (implode (lit "::"))))
                                        [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                            [ast.Con (some («namespace».Short (implode (lit "::"))))
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "num_to_display"))),
                                                      ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "fst"))),
                                                          Ident («namespace».Short (implode (lit "v27")))]],
                                                  ast.Con (some («namespace».Short (implode (lit "::"))))
                                                    [ast.App Opapp
                                                        [Ident («namespace».Short (implode (lit "num_set_to_display"))),
                                                          ast.App Opapp
                                                            [Ident («namespace».Short (implode (lit "snd"))),
                                                              Ident («namespace».Short (implode (lit "v27")))]],
                                                      ast.Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          ast.Con (some («namespace».Short (implode (lit "[]")))) []]])],
                            ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "num_to_display"))),
                                    Ident («namespace».Short (implode (lit "v29")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "num_to_display"))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]])])))),
      (implode (lit "data_prog_to_display_list"), implode (lit "v3"),
        ast.Fun (implode (lit "v4"))
          (ast.Fun (implode (lit "v5"))
            (ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  ast.Con (some («namespace».Short (implode (lit "[]")))) []),
                (ast.Pcon (some («namespace».Short (implode (lit "::"))))
                    [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                  ast.If
                    (ast.App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), ast.Lit (IntLit (int_of_num 0))])
                    (ast.Con (some («namespace».Short (implode (lit "[]")))) [])
                    (ast.Con (some («namespace».Short (implode (lit "::"))))
                      [ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                    ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          ast.Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        ast.App Opapp
                          [ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "data_prog_to_display_list"))),
                                    ast.Let (some (implode (lit "k")))
                                      (ast.App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          ast.Lit (IntLit (int_of_num 1))])
                                      (ast.If
                                        (ast.App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            ast.Lit (IntLit (int_of_num 0))])
                                        (ast.Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v1")))]]))])))]
    (implode (lit "data_prog_to_display"))

/- HOL4: explorerProg_env_82 =
  write «data_prog_to_display» data_prog_to_display_v
    (write «data_prog_to_display_list» data_prog_to_display_list_v explorerProg_env_81) -/
def explorerProg_env_82 : sem_env v :=
  write (implode (lit "data_prog_to_display")) data_prog_to_display_v
    (write (implode (lit "data_prog_to_display_list")) data_prog_to_display_list_v explorerProg_env_81)

/- HOL4: data_fun_to_display_v =
  Closure (merge_env explorerProg_env_82 (merge_env decProg_env_4 init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «Tuple»))
                      [Con (SOME (Short «::»))
                         [Con (SOME (Short «String_1»)) [Lit (StrLit «func»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «String_1»))
                               [App Opapp
                                  [App Opapp [Var (Short «attach_name»); Var (Short «v7»)];
                                   Con (SOME (Short «Some»)) [Var (Short «v6»)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Tuple»))
                                  [App Opapp
                                     [App Opapp [Var (Long «List» (Short «genlist»)); Var (Short «num_to_display»)];
                                      Var (Short «v4»)]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_prog_to_display»); Lit (IntLit 1000000000)];
                                         Var (Short «v7»)]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]])])])])) -/
def data_fun_to_display_v : v :=
  Closure (merge_env explorerProg_env_82 (merge_env decProg_env_4 init_env)) (implode (lit "v7"))
    (ast.Fun (implode (lit "v8"))
      (ast.Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(ast.Pcon none [ast.Pvar (implode (lit "v6")), ast.Pvar (implode (lit "v5"))],
            ast.Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(ast.Pcon none [ast.Pvar (implode (lit "v4")), ast.Pvar (implode (lit "v3"))],
                  ast.Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(ast.Pcon none [ast.Pvar (implode (lit "v2")), ast.Pvar (implode (lit "v1"))],
                        ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                          [ast.Con (some («namespace».Short (implode (lit "::"))))
                              [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                  [ast.Lit (StrLit (implode (lit "func")))],
                                ast.Con (some («namespace».Short (implode (lit "::"))))
                                  [ast.Con (some («namespace».Short (implode (lit "String_1"))))
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "attach_name"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            ast.Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v6")))]]],
                                    ast.Con (some («namespace».Short (implode (lit "::"))))
                                      [ast.Con (some («namespace».Short (implode (lit "Tuple"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "genlist")))),
                                                    Ident («namespace».Short (implode (lit "num_to_display")))],
                                                Ident («namespace».Short (implode (lit "v4")))]],
                                        ast.Con (some («namespace».Short (implode (lit "::"))))
                                          [ast.App Opapp
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "data_prog_to_display"))),
                                                        ast.Lit (IntLit (int_of_num 1000000000))],
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            ast.Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])]))

/- HOL4: explorerProg_env_83 = write «data_fun_to_display» data_fun_to_display_v explorerProg_env_82 -/
def explorerProg_env_83 : sem_env v :=
  write (implode (lit "data_fun_to_display")) data_fun_to_display_v explorerProg_env_82

/- HOL4: explorerProg_env_84 =
  write_cons «Bvi_worker» (0,TypeStamp «Bvi_worker» 96 2)
    (write_cons «Stub» (0,TypeStamp «Stub» 96 1)
       (write_cons «Mustinline» (0,TypeStamp «Mustinline» 96 0) explorerProg_env_83)) -/
def explorerProg_env_84 : sem_env v :=
  write_cons (implode (lit "Bvi_worker")) (0, TypeStamp (implode (lit "Bvi_worker")) 96 2)
    (write_cons (implode (lit "Stub")) (0, TypeStamp (implode (lit "Stub")) 96 1)
      (write_cons (implode (lit "Mustinline")) (0, TypeStamp (implode (lit "Mustinline")) 96 0) explorerProg_env_83))

/- HOL4: explorerProg_env_85 = write_cons «Metadata» (2,TypeStamp «Metadata» 97 0) explorerProg_env_84 -/
def explorerProg_env_85 : sem_env v :=
  write_cons (implode (lit "Metadata")) (2, TypeStamp (implode (lit "Metadata")) 97 0) explorerProg_env_84

end explorerProg
