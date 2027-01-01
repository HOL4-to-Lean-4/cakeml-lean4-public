import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.FromDataProg
import CakeML.Compiler.Bootstrap.Translation.FromWordProg
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.AsmSize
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
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.FromWordProg11
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_dataProg
open HOL
open ag32Prog (ASM_BINOP_TYPE)
open asm (binop)
open ast (Andalso App Arith BoolT CharT Compare Con Equality Explode FromTo Fun Gt Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar RoundDown Shift StrLit StrT Test W64 W8 Word64 Word8 WordT arith div_round lop op opb pat prim_type shift test word_size)
open data_to_word (Add_code Add_location AnyArith_location AppendLenLoop_location AppendMainLoop_location Append_location Bignum_location Bitwise ByteCopyAdd_code ByteCopyAdd_location ByteCopyAlign_location ByteCopyLoop_location ByteCopyNew_location ByteCopySub_code ByteCopySub_location ByteCopy_location Carried Compare1_location Compare_location Div_code Div_location Equal1_location Equal_location FromList1_location FromList_location GiveUp InstallData_location Install_location LongDiv1_location LongDiv_location MemCopy_location Mod_code Mod_location Mul_code Mul_location RefArray_location RefByte_location Replicate_location ScanEq_location ScanNeq_location SmallnumDivMod_location StringCmpLoop_location Sub_code Sub_location WordCopyAdd_location WordCopyLoop_location WordCopySub_location WordCopy_location XorLoop_location word64_tag word_op_type)
open from_wordProg (WORDLANG_EXP_TYPE WORDLANG_PROG_TYPE from_wordProg_env_403)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open wordLang (prog)

/- HOL4: data_to_word_adjust_var_v =
  Closure (merge_env empty_env (merge_env from_wordProg_env_403 init_env)) «v1»
    (App (Arith Add IntT) [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]; Lit (IntLit 2)]) -/
def data_to_word_adjust_var_v : v :=
  Closure (merge_env empty_env (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (App (Arith ast.Add IntT)
      [App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 2))])

/- HOL4: from_dataProg_env = write «data_to_word_adjust_var» data_to_word_adjust_var_v empty_env -/
def from_dataProg_env : sem_env v :=
  write (implode (lit "data_to_word_adjust_var")) data_to_word_adjust_var_v empty_env

/- HOL4: data_to_word_adjust_set_v =
  Closure (merge_env from_dataProg_env (merge_env from_wordProg_env_403 init_env)) «v4»
    (App Opapp
       [Var (Short «sptree_fromalist»);
        App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»));
              Fun «v3»
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)]; Con NONE []])])];
           App Opapp [Var (Short «toalist»); Var (Short «v4»)]]]) -/
def data_to_word_adjust_set_v : v :=
  Closure (merge_env from_dataProg_env (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Fun (implode (lit "v3"))
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Con none []])])],
            App Opapp
              [Ident («namespace».Short (implode (lit "toalist"))), Ident («namespace».Short (implode (lit "v4")))]]])

/- HOL4: from_dataProg_env_0 = write «data_to_word_adjust_set» data_to_word_adjust_set_v from_dataProg_env -/
def from_dataProg_env_0 : sem_env v :=
  write (implode (lit "data_to_word_adjust_set")) data_to_word_adjust_set_v from_dataProg_env

/- HOL4: data_to_word_make_header_v =
  Closure (merge_env from_dataProg_env_0 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v4»
       (Fun «v3»
          (Let (SOME «v1»)
             (Let (SOME «k»)
                (App (Arith Sub IntT)
                   [App Opapp
                      [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                       App Opapp
                         [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                          Var (Short «v2»)]];
                    App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                       Var (Short «v2»)]])
                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))
             (App (Arith Add IntT)
                [App (Arith Add IntT)
                   [App (Arith Mul IntT)
                      [Var (Short «v3»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)]];
                    App (Arith Mul IntT) [Var (Short «v4»); Lit (IntLit 4)]]; Lit (IntLit 3)])))) -/
def data_to_word_make_header_v : v :=
  Closure (merge_env from_dataProg_env_0 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Let (some (implode (lit "v1")))
          (Let (some (implode (lit "k")))
            (App (Arith ast.Sub IntT)
              [App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                        Ident («namespace».Short (implode (lit "v2")))]],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                    Ident («namespace».Short (implode (lit "v2")))]])
            (If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
          (App (Arith ast.Add IntT)
            [App (Arith ast.Add IntT)
                [App (Arith ast.Mul IntT)
                    [Ident («namespace».Short (implode (lit "v3"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App (Arith ast.Mul IntT)
                    [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 4))]],
              Lit (IntLit (int_of_num 3))]))))

/- HOL4: from_dataProg_env_1 = write «data_to_word_make_header» data_to_word_make_header_v from_dataProg_env_0 -/
def from_dataProg_env_1 : sem_env v :=
  write (implode (lit "data_to_word_make_header")) data_to_word_make_header_v from_dataProg_env_0

/- HOL4: data_to_word_get_gen_size_1_v =
  Closure (merge_env from_dataProg_env_1 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],
            App (Arith Sub IntT)
              [Lit (IntLit 0); App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v3»)]]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            If
              (App (Test (Compare Lt) IntT)
                 [App (Arith Mul IntT)
                    [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v3»)]; Var (Short «v2»)];
                  App Opapp
                    [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                     App Opapp [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v3»)]]])
              (App (Arith Mul IntT)
                 [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v3»)]; Var (Short «v2»)])
              (App (Arith Sub IntT)
                 [Lit (IntLit 0); App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v3»)]]))])) -/
def data_to_word_get_gen_size_1_v : v :=
  Closure (merge_env from_dataProg_env_1 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            App (Arith ast.Sub IntT)
              [Lit (IntLit (int_of_num 0)),
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "asm_arch_bytes")))),
                    Ident («namespace».Short (implode (lit "v3")))]]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            If
              (App (Test (Compare Lt) IntT)
                [App (Arith ast.Mul IntT)
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "asm_arch_width_bits")))),
                          Ident («namespace».Short (implode (lit "v3")))]]])
              (App (Arith ast.Mul IntT)
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v2")))])
              (App (Arith ast.Sub IntT)
                [Lit (IntLit (int_of_num 0)),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                      Ident («namespace».Short (implode (lit "v3")))]]))]))

/- HOL4: from_dataProg_env_2 = write «data_to_word_get_gen_size_1» data_to_word_get_gen_size_1_v from_dataProg_env_1 -/
def from_dataProg_env_2 : sem_env v :=
  write (implode (lit "data_to_word_get_gen_size_1")) data_to_word_get_gen_size_1_v from_dataProg_env_1

/- HOL4: data_to_word_tag_mask_v =
  Closure (merge_env from_dataProg_env_2 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Let (SOME «v1»)
       (Let (SOME «k»)
          (App (Arith Sub IntT)
             [App Opapp
                [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                 App Opapp
                   [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»)); Var (Short «v2»)]];
              App Opapp
                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»)); Var (Short «v2»)]])
          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))
       (If (App (Test (Compare Leq) IntT) [Var (Short «v1»); Lit (IntLit 2)]) (Lit (IntLit 0))
          (Let (SOME «k»)
             (App (Arith Sub IntT)
                [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)]; Lit (IntLit 4)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))))) -/
def data_to_word_tag_mask_v : v :=
  Closure (merge_env from_dataProg_env_2 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Let (some (implode (lit "v1")))
      (Let (some (implode (lit "k")))
        (App (Arith ast.Sub IntT)
          [App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "asm_arch_width_bits")))),
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                    Ident («namespace».Short (implode (lit "v2")))]],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                Ident («namespace».Short (implode (lit "v2")))]])
        (If (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
      (If (App (Test (Compare Leq) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))])
        (Lit (IntLit (int_of_num 0)))
        (Let (some (implode (lit "k")))
          (App (Arith ast.Sub IntT)
            [App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v1")))],
              Lit (IntLit (int_of_num 4))])
          (If
            (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))))

/- HOL4: from_dataProg_env_3 = write «data_to_word_tag_mask» data_to_word_tag_mask_v from_dataProg_env_2 -/
def from_dataProg_env_3 : sem_env v :=
  write (implode (lit "data_to_word_tag_mask")) data_to_word_tag_mask_v from_dataProg_env_2

/- HOL4: data_to_word_encode_header_v =
  Closure (merge_env from_dataProg_env_3 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (If
             (Log Andalso
                (App (Test (Compare Lt) IntT)
                   [Var (Short «v3»);
                    App Opapp
                      [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                       Let (SOME «k»)
                         (App (Arith Sub IntT)
                            [Let (SOME «k»)
                               (App (Arith Sub IntT)
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v1»)]];
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                      Var (Short «v1»)]])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»))); Lit (IntLit 2)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]])
                (Log Andalso
                   (App (Test (Compare Lt) IntT)
                      [Var (Short «v3»);
                       App (Arith (Div RoundDown) IntT)
                         [App Opapp
                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                             App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]]; Lit (IntLit 16)]])
                   (Log Andalso
                      (App (Test (Compare Lt) IntT)
                         [Var (Short «v2»);
                          App Opapp
                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                             Let (SOME «k»)
                               (App (Arith Sub IntT)
                                  [App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v1»)]]; Lit (IntLit 4)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))]])
                      (App (Test (Compare Lt) IntT)
                         [Var (Short «v2»);
                          App Opapp
                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                             App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                Var (Short «v1»)]]]))))
             (Con (SOME (Short «Some»))
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «data_to_word_make_header»); Var (Short «v1»)]; Var (Short «v3»)];
                    Var (Short «v2»)]]) (Con (SOME (Short «None»)) [])))) -/
def data_to_word_encode_header_v : v :=
  Closure (merge_env from_dataProg_env_3 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (If
          (Log Andalso
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v1")))]],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                    Ident («namespace».Short (implode (lit "v1")))]])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                          Lit (IntLit (int_of_num 2))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])
            (Log Andalso
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v3"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "asm_arch_width_bits")))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                  Ident («namespace».Short (implode (lit "v1")))]]],
                      Lit (IntLit (int_of_num 16))]])
              (Log Andalso
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                      Ident («namespace».Short (implode (lit "v1")))]],
                              Lit (IntLit (int_of_num 4))])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                            Ident («namespace».Short (implode (lit "v1")))]]]))))
          (Con (some («namespace».Short (implode (lit "Some"))))
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_make_header"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v2")))]])
          (Con (some («namespace».Short (implode (lit "None")))) []))))

/- HOL4: from_dataProg_env_4 = write «data_to_word_encode_header» data_to_word_encode_header_v from_dataProg_env_3 -/
def from_dataProg_env_4 : sem_env v :=
  write (implode (lit "data_to_word_encode_header")) data_to_word_encode_header_v from_dataProg_env_3

/- HOL4: data_to_word_storeeach_v =
  Recclosure (merge_env from_dataProg_env_4 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_storeeach»,«v3»,
      Fun «v6»
        (Fun «v5»
           (Fun «v4»
              (Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                     [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                        [Con (SOME (Long «from_wordProg» (Short «Op»)))
                           [Con (SOME (Short «Add»)) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v6»)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v4»)];
                                  Con (SOME (Short «[]»)) []]]]; Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «data_to_word_storeeach»); Var (Short «v3»)]; Var (Short «v6»)];
                            Var (Short «v1»)];
                         App (Arith Add IntT)
                           [Var (Short «v4»);
                            App Opapp
                              [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                               App Opapp
                                 [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                  Var (Short «v3»)]]]]])]))))] «data_to_word_storeeach» -/
def data_to_word_storeeach_v : v :=
  Recclosure (merge_env from_dataProg_env_4 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_storeeach"), implode (lit "v3"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v4"))
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1")))))
                      []),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Store_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Ident («namespace».Short (implode (lit "v6")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Ident («namespace».Short (implode (lit "v4")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_storeeach"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v1")))],
                            App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v4"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_bytes")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v3")))]]]]])]))))]
    (implode (lit "data_to_word_storeeach"))

/- HOL4: from_dataProg_env_5 = write «data_to_word_storeeach» data_to_word_storeeach_v from_dataProg_env_4 -/
def from_dataProg_env_5 : sem_env v :=
  write (implode (lit "data_to_word_storeeach")) data_to_word_storeeach_v from_dataProg_env_4

/- HOL4: data_to_word_all_ones_v =
  Closure (merge_env from_dataProg_env_5 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (If (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)]) (Lit (IntLit 0))
          (Let (SOME «k»)
             (App (Arith Sub IntT)
                [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)];
                 App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v2»)]])
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))))) -/
def data_to_word_all_ones_v : v :=
  Closure (merge_env from_dataProg_env_5 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (App (Test (Compare Leq) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
        (Lit (IntLit (int_of_num 0)))
        (Let (some (implode (lit "k")))
          (App (Arith ast.Sub IntT)
            [App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v1")))],
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v2")))]])
          (If
            (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))))

/- HOL4: from_dataProg_env_6 = write «data_to_word_all_ones» data_to_word_all_ones_v from_dataProg_env_5 -/
def from_dataProg_env_6 : sem_env v :=
  write (implode (lit "data_to_word_all_ones")) data_to_word_all_ones_v from_dataProg_env_5

/- HOL4: data_to_word_maxout_bits_v =
  Closure (merge_env from_dataProg_env_6 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (If
             (App (Test (Compare Lt) IntT)
                [Var (Short «v2»);
                 Let (SOME «k»)
                   (App (Arith Sub IntT)
                      [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v3»)]; Lit (IntLit 1)])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))])
             (App (Arith Mul IntT)
                [Var (Short «v2»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)]])
             (App Opapp
                [App Opapp
                   [Var (Short «data_to_word_all_ones»); App (Arith Add IntT) [Var (Short «v1»); Var (Short «v3»)]];
                 Var (Short «v1»)])))) -/
def data_to_word_maxout_bits_v : v :=
  Closure (merge_env from_dataProg_env_6 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (If
          (App (Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v2"))),
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Lit (IntLit (int_of_num 1))])
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
          (App (Arith ast.Mul IntT)
            [Ident («namespace».Short (implode (lit "v2"))),
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v1")))]])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "data_to_word_all_ones"))),
                  App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3")))]],
              Ident («namespace».Short (implode (lit "v1")))]))))

/- HOL4: from_dataProg_env_7 = write «data_to_word_maxout_bits» data_to_word_maxout_bits_v from_dataProg_env_6 -/
def from_dataProg_env_7 : sem_env v :=
  write (implode (lit "data_to_word_maxout_bits")) data_to_word_maxout_bits_v from_dataProg_env_6

/- HOL4: data_to_word_ptr_bits_v =
  Closure (merge_env from_dataProg_env_7 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (App Opapp
             [App Opapp
                [Var (Short «int_bitwise_int_or»);
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «data_to_word_maxout_bits»); Var (Short «v3»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»));
                          Var (Short «v1»)]];
                    App (Arith Add IntT)
                      [Lit (IntLit 1);
                       App Opapp
                         [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                          Var (Short «v1»)]]]];
              App Opapp
                [App Opapp
                   [App Opapp [Var (Short «data_to_word_maxout_bits»); Var (Short «v2»)];
                    App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                       Var (Short «v1»)]]; Lit (IntLit 1)]]))) -/
def data_to_word_ptr_bits_v : v :=
  Closure (merge_env from_dataProg_env_7 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_maxout_bits"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App (Arith ast.Add IntT)
                      [Lit (IntLit (int_of_num 1)),
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                            Ident («namespace».Short (implode (lit "v1")))]]]],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_maxout_bits"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                        Ident («namespace».Short (implode (lit "v1")))]],
                Lit (IntLit (int_of_num 1))]])))

/- HOL4: from_dataProg_env_8 = write «data_to_word_ptr_bits» data_to_word_ptr_bits_v from_dataProg_env_7 -/
def from_dataProg_env_8 : sem_env v :=
  write (implode (lit "data_to_word_ptr_bits")) data_to_word_ptr_bits_v from_dataProg_env_7

/- HOL4: data_to_word_real_addr_v =
  Closure (merge_env from_dataProg_env_8 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v4»
       (Let (SOME «v2»)
          (App Opapp
             [Var (Long «from_labProg» (Short «asm_arch_shift»));
              App Opapp
                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»)); Var (Short «v3»)]])
          (Let (SOME «v1»)
             (App Opapp [Var (Long «from_stackProg» (Short «data_to_word_shift_length»)); Var (Short «v3»)])
             (If
                (Log Andalso (App (Test Equal IntT) [Var (Short «v2»); Var (Short «v1»)])
                   (Log Andalso
                      (App (Test Equal IntT)
                         [App Opapp
                            [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                             Var (Short «v3»)]; Lit (IntLit 0)])
                      (App (Test Equal IntT)
                         [App Opapp
                            [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»));
                             Var (Short «v3»)]; Lit (IntLit 0)])))
                (Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «Add»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                         [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Sub»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v4»)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]])
                (If
                   (App (Test (Compare Leq) IntT)
                      [Var (Short «v2»);
                       App (Arith Add IntT)
                         [App Opapp
                            [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefpad_bits»));
                             Var (Short «v3»)]; Lit (IntLit 1)]])
                   (Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Add»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                            [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v4»)];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                  [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]])
                   (Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Add»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                            [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                               [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                  [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                   Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v4»)];
                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]];
                             Con (SOME (Short «[]»)) []]]])))))) -/
def data_to_word_real_addr_v : v :=
  Closure (merge_env from_dataProg_env_8 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Let (some (implode (lit "v2")))
        (App Opapp
          [Ident («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "asm_arch_shift")))),
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                Ident («namespace».Short (implode (lit "v3")))]])
        (Let (some (implode (lit "v1")))
          (App Opapp
            [Ident
                («namespace».Long (implode (lit "from_stackProg"))
                  («namespace».Short (implode (lit "data_to_word_shift_length")))),
              Ident («namespace».Short (implode (lit "v3")))])
          (If
            (Log Andalso
              (App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])
              (Log Andalso
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Lit (IntLit (int_of_num 0))])
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Lit (IntLit (int_of_num 0))])))
            (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
              [Con (some («namespace».Short (implode (lit "Add")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Lookup")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "Currheap")))))
                          []],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Ident («namespace».Short (implode (lit "v4")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
            (If
              (App (Test (Compare Leq) IntT)
                [Ident («namespace».Short (implode (lit "v2"))),
                  App (Arith ast.Add IntT)
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefpad_bits")))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Lit (IntLit (int_of_num 1))]])
              (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                [Con (some («namespace».Short (implode (lit "Add")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Lookup")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Currheap")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Shift_2")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v4")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v1"))),
                                        Ident («namespace».Short (implode (lit "v2")))])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
              (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                [Con (some («namespace».Short (implode (lit "Add")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Lookup")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Currheap")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Shift_2")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Shift_2")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Ident («namespace».Short (implode (lit "v4")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Ident («namespace».Short (implode (lit "v1")))]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Ident («namespace».Short (implode (lit "v2")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]))))))

/- HOL4: from_dataProg_env_9 = write «data_to_word_real_addr» data_to_word_real_addr_v from_dataProg_env_8 -/
def from_dataProg_env_9 : sem_env v :=
  write (implode (lit "data_to_word_real_addr")) data_to_word_real_addr_v from_dataProg_env_8

/- HOL4: data_to_word_real_offset_v =
  Closure (merge_env from_dataProg_env_9 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «from_wordProg» (Short «Op»)))
          [Con (SOME (Short «Add»)) [];
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                [App Opapp
                   [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                    App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                       Var (Short «v1»)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                   [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v2»)];
                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                      [Let (SOME «k»)
                         (App (Arith Sub IntT)
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]; Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]])) -/
def data_to_word_real_offset_v : v :=
  Closure (merge_env from_dataProg_env_9 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
        [Con (some («namespace».Short (implode (lit "Add")))) [],
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                          Ident («namespace».Short (implode (lit "v1")))]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_shift")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v1")))]],
                                Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: from_dataProg_env_10 = write «data_to_word_real_offset» data_to_word_real_offset_v from_dataProg_env_9 -/
def from_dataProg_env_10 : sem_env v :=
  write (implode (lit "data_to_word_real_offset")) data_to_word_real_offset_v from_dataProg_env_9

/- HOL4: data_to_word_real_byte_offset_v =
  Closure (merge_env from_dataProg_env_10 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
          [Con (SOME (Long «Ast» (Short «Lsr»))) [];
           Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v2»)];
           Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]])) -/
def data_to_word_real_byte_offset_v : v :=
  Closure (merge_env from_dataProg_env_10 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
            [Ident («namespace».Short (implode (lit "v2")))],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
            [Lit (IntLit (int_of_num 1))]]))

/- HOL4: from_dataProg_env_11 =
  write «data_to_word_real_byte_offset» data_to_word_real_byte_offset_v from_dataProg_env_10 -/
def from_dataProg_env_11 : sem_env v :=
  write (implode (lit "data_to_word_real_byte_offset")) data_to_word_real_byte_offset_v from_dataProg_env_10

/- HOL4: data_to_word_real_bit_offset_v =
  Closure (merge_env from_dataProg_env_11 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
          [Con (SOME (Long «Ast» (Short «Lsr»))) [];
           Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v2»)];
           Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 4)]])) -/
def data_to_word_real_bit_offset_v : v :=
  Closure (merge_env from_dataProg_env_11 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
            [Ident («namespace».Short (implode (lit "v2")))],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
            [Lit (IntLit (int_of_num 4))]]))

/- HOL4: from_dataProg_env_12 = write «data_to_word_real_bit_offset» data_to_word_real_bit_offset_v from_dataProg_env_11 -/
def from_dataProg_env_12 : sem_env v :=
  write (implode (lit "data_to_word_real_bit_offset")) data_to_word_real_bit_offset_v from_dataProg_env_11

/- HOL4: WORDLANG_PROG_TYPE GiveUp data_to_word_giveup_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_dataProg_env_12 (merge_env from_wordProg_env_403 init_env))
      (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
            [Lit (IntLit 1); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit (-1))]];
          Con (SOME (Long «from_wordProg» (Short «Alloc»)))
            [Lit (IntLit 1); Con NONE [Con (SOME (Short «Ls»)) [Con NONE []]; Con (SOME (Short «Ln»)) []]]])
      (build_state (refs ++ refs') po') data_to_word_giveup_v ∧
    (no_change_refs
       (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
             [Lit (IntLit 1); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit (-1))]];
           Con (SOME (Long «from_wordProg» (Short «Alloc»)))
             [Lit (IntLit 1); Con NONE [Con (SOME (Short «Ls»)) [Con NONE []]; Con (SOME (Short «Ln»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def data_to_word_giveup_v : v := (HOL.Aux.specPick fun x => WORDLANG_PROG_TYPE GiveUp x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_dataProg_env_12 (merge_env from_wordProg_env_403 init_env))
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
            [Con
                (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 1)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg"))
                        («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (-int_of_num 1))]],
              Con
                (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Alloc")))))
                [Lit (IntLit (int_of_num 1)),
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ls")))) [Con none []],
                      Con (some («namespace».Short (implode (lit "Ln")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (-int_of_num 1))]],
                Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Alloc")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Ls")))) [Con none []],
                        Con (some («namespace».Short (implode (lit "Ln")))) []]]]) →
          refs' = [])).val

/- HOL4: from_dataProg_env_13 = write «data_to_word_giveup» data_to_word_giveup_v from_dataProg_env_12 -/
def from_dataProg_env_13 : sem_env v :=
  write (implode (lit "data_to_word_giveup")) data_to_word_giveup_v from_dataProg_env_12

/- HOL4: data_to_word_list_seq_v =
  Recclosure (merge_env from_dataProg_env_13 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_list_seq»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                [Var (Short «v4»);
                 App Opapp
                   [Var (Short «data_to_word_list_seq»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])]
    «data_to_word_list_seq» -/
def data_to_word_list_seq_v : v :=
  Recclosure (merge_env from_dataProg_env_13 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_list_seq"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1")))))
                []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v4")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                      [Ident («namespace».Short (implode (lit "v4"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]]])])])]
    (implode (lit "data_to_word_list_seq"))

/- HOL4: from_dataProg_env_14 = write «data_to_word_list_seq» data_to_word_list_seq_v from_dataProg_env_13 -/
def from_dataProg_env_14 : sem_env v :=
  write (implode (lit "data_to_word_list_seq")) data_to_word_list_seq_v from_dataProg_env_13

/- HOL4: data_to_word_writeword32_on_32_v =
  Closure (merge_env from_dataProg_env_14 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 1);
                       Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                         [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]; Var (Short «v4»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 3); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]; Lit (IntLit 3)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) [];
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Add»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                              [App (Arith Mul IntT)
                                                 [Lit (IntLit 2);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]]; Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                              [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                 [Con (SOME (Short «Sub»)) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                          [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                                                        Con (SOME (Short «[]»)) []]]];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                 [Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App Opapp
                                                          [Var
                                                             (Long «from_stackProg» (Short «data_to_word_shift_length»));
                                                           Var (Short «v1»)];
                                                        App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v1»)]]])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]]])))) -/
def data_to_word_writeword32_on_32_v : v :=
  Closure (merge_env from_dataProg_env_14 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 1)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Lookup")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Nextfree")))))
                            []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Store_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 3)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Store_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Lit (IntLit (int_of_num 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Set_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Nextfree")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Op")))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [App (Arith ast.Mul IntT)
                                                        [Lit (IntLit (int_of_num 2)),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                  Ident («namespace».Short (implode (lit "v1")))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsl")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Lit (IntLit (int_of_num 1))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Lookup")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_stackProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Currheap")))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Let (some (implode (lit "k")))
                                                            (App (Arith ast.Sub IntT)
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_shift_length")))),
                                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_shift")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]]])
                                                            (If
                                                              (App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Lit (IntLit (int_of_num 0))])
                                                              (Lit (IntLit (int_of_num 0)))
                                                              (Ident («namespace».Short (implode (lit "k")))))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))))

/- HOL4: from_dataProg_env_15 =
  write «data_to_word_writeword32_on_32» data_to_word_writeword32_on_32_v from_dataProg_env_14 -/
def from_dataProg_env_15 : sem_env v :=
  write (implode (lit "data_to_word_writeword32_on_32")) data_to_word_writeword32_on_32_v from_dataProg_env_14

/- HOL4: data_to_word_writeword64_on_32_v =
  Closure (merge_env from_dataProg_env_15 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (App Opapp
                   [Var (Short «data_to_word_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 1);
                          Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                            [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                            [Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]; Var (Short «v5»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                               [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                           [App (Arith Mul IntT)
                                              [Lit (IntLit 2);
                                               App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                     Var (Short «v1»)]]]]; Con (SOME (Short «[]»)) []]]];
                                Var (Short «v4»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 3);
                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                      Lit (IntLit 3)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                        [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Add»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 3);
                                                        App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v1»)]]]]; Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Or»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                    [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                     Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                       [Con (SOME (Short «Sub»)) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                             [Lit (IntLit 1)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                                [Con (SOME (Long «from_stackProg» (Short «Currheap»)))
                                                                   []]; Con (SOME (Short «[]»)) []]]];
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Let (SOME «k»)
                                                          (App (Arith Sub IntT)
                                                             [App Opapp
                                                                [Var
                                                                   (Long «from_stackProg»
                                                                      (Short «data_to_word_shift_length»));
                                                                 Var (Short «v1»)];
                                                              App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v1»)]]])
                                                          (If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                             (Var (Short «k»)))]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «[]»)) []]]]]]]]]))))) -/
def data_to_word_writeword64_on_32_v : v :=
  Closure (merge_env from_dataProg_env_15 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (App Opapp
              [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 1)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Lookup")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Nextfree")))))
                              []]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Store_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Store_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [App (Arith ast.Mul IntT)
                                                  [Lit (IntLit (int_of_num 2)),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v1")))]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 3)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Ident («namespace».Short (implode (lit "v3")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Store_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Lit (IntLit (int_of_num 3))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Set_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_stackProg"))
                                                  («namespace».Short (implode (lit "Nextfree")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Op")))))
                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 1))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [App (Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 3)),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_bytes")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Shift_2")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lsl")))))
                                                              [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Var_1")))))
                                                                      [Lit (IntLit (int_of_num 1))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lookup")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_stackProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Currheap")))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Let (some (implode (lit "k")))
                                                                  (App (Arith ast.Sub IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_stackProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "data_to_word_shift_length")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "asm_arch_shift")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))]]])
                                                                  (If
                                                                    (App (Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (Lit (IntLit (int_of_num 0)))
                                                                    (Ident («namespace».Short (implode (lit "k")))))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))))

/- HOL4: from_dataProg_env_16 =
  write «data_to_word_writeword64_on_32» data_to_word_writeword64_on_32_v from_dataProg_env_15 -/
def from_dataProg_env_16 : sem_env v :=
  write (implode (lit "data_to_word_writeword64_on_32")) data_to_word_writeword64_on_32_v from_dataProg_env_15

/- HOL4: data_to_word_wordop64_on_32_v =
  Closure (merge_env from_dataProg_env_16 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «explorerProg» (Short «Andw»))) [],
         App Opapp
           [Var (Short «data_to_word_list_seq»);
            Con (SOME (Short «::»))
              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                 [Lit (IntLit 29); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                    [Lit (IntLit 27); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                       [Lit (IntLit 33);
                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                          [Con (SOME (Short «And»)) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                 Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 31);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «And»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 21)];
                                    Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Orw»))) [],
         App Opapp
           [Var (Short «data_to_word_list_seq»);
            Con (SOME (Short «::»))
              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                 [Lit (IntLit 29); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                    [Lit (IntLit 27); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                       [Lit (IntLit 33);
                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                          [Con (SOME (Short «Or»)) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                 Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 31);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Or»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 21)];
                                    Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Xor_1»))) [],
         App Opapp
           [Var (Short «data_to_word_list_seq»);
            Con (SOME (Short «::»))
              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                 [Lit (IntLit 29); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                    [Lit (IntLit 27); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                       [Lit (IntLit 33);
                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                          [Con (SOME (Short «Xor»)) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                 Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 31);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Xor»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 21)];
                                    Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Add_1»))) [],
         App Opapp
           [Var (Short «data_to_word_list_seq»);
            Con (SOME (Short «::»))
              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                 [Lit (IntLit 29); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                    [Lit (IntLit 27); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Addcarry»))
                             [Lit (IntLit 33); Lit (IntLit 13); Lit (IntLit 23); Lit (IntLit 29)]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                          [Con (SOME (Short «Arith»))
                             [Con (SOME (Short «Addcarry»))
                                [Lit (IntLit 31); Lit (IntLit 11); Lit (IntLit 21); Lit (IntLit 29)]]];
                        Con (SOME (Short «[]»)) []]]]]]);
        (Pcon (SOME (Long «explorerProg» (Short «Sub_1»))) [],
         App Opapp
           [Var (Short «data_to_word_list_seq»);
            Con (SOME (Short «::»))
              [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                 [Lit (IntLit 29); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                    [Lit (IntLit 27);
                     Con (SOME (Long «from_wordProg» (Short «Op»)))
                       [Con (SOME (Short «Xor»)) [];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit (-1))];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                              Con (SOME (Short «[]»)) []]]]];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                       [Con (SOME (Short «Arith»))
                          [Con (SOME (Short «Addcarry»))
                             [Lit (IntLit 33); Lit (IntLit 13); Lit (IntLit 27); Lit (IntLit 29)]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 27);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Xor»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit (-1))];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 21)];
                                    Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                             [Con (SOME (Short «Arith»))
                                [Con (SOME (Short «Addcarry»))
                                   [Lit (IntLit 31); Lit (IntLit 11); Lit (IntLit 27); Lit (IntLit 29)]]];
                           Con (SOME (Short «[]»)) []]]]]]])]) -/
def data_to_word_wordop64_on_32_v : v :=
  Closure (merge_env from_dataProg_env_16 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Andw"))))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 29)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 27)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 33)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "And")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 13))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 23))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 31)),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "And")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 11))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 21))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Orw"))))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 29)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 27)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 33)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Or")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 13))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 23))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 31)),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 11))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 21))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xor_1"))))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 29)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 27)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 33)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 13))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 23))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 31)),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Lit (IntLit (int_of_num 11))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 21))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_1"))))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 29)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 27)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Inst_1")))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                    [Lit (IntLit (int_of_num 33)), Lit (IntLit (int_of_num 13)),
                                      Lit (IntLit (int_of_num 23)), Lit (IntLit (int_of_num 29))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Inst_1")))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                        [Lit (IntLit (int_of_num 31)), Lit (IntLit (int_of_num 11)),
                                          Lit (IntLit (int_of_num 21)), Lit (IntLit (int_of_num 29))]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_1"))))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 29)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 1))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 27)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Xor")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (-int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 23))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Inst_1")))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                    [Lit (IntLit (int_of_num 33)), Lit (IntLit (int_of_num 13)),
                                      Lit (IntLit (int_of_num 27)), Lit (IntLit (int_of_num 29))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 27)),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Lit (IntLit (-int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 21))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                            [Lit (IntLit (int_of_num 31)), Lit (IntLit (int_of_num 11)),
                                              Lit (IntLit (int_of_num 27)), Lit (IntLit (int_of_num 29))]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])])

/- HOL4: from_dataProg_env_17 = write «data_to_word_wordop64_on_32» data_to_word_wordop64_on_32_v from_dataProg_env_16 -/
def from_dataProg_env_17 : sem_env v :=
  write (implode (lit "data_to_word_wordop64_on_32")) data_to_word_wordop64_on_32_v from_dataProg_env_16

/- HOL4: data_to_word_shiftvar_v =
  Closure (merge_env from_dataProg_env_17 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v4»
       (Fun «v5»
          (Fun «v3»
             (If (App Equality [Var (Short «v4»); Con (SOME (Long «Ast» (Short «Ror»))) []])
                (Let (SOME «v1»)
                   (If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v2»)]) (Var (Short «v3»))
                      (App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Var (Short «v2»)]))
                   (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                      (Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)])
                      (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                         [Var (Short «v4»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)];
                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]])))
                (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                   (Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)])
                   (If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v3»)])
                      (If (App Equality [Var (Short «v4»); Con (SOME (Long «Ast» (Short «Asr»))) []])
                         (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                            [Var (Short «v4»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                               [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)))]])
                         (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]))
                      (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                         [Var (Short «v4»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)];
                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)]]))))))) -/
def data_to_word_shiftvar_v : v :=
  Closure (merge_env from_dataProg_env_17 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v3"))
          (If
            (App Equality
              [Ident («namespace».Short (implode (lit "v4"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) []])
            (Let (some (implode (lit "v1")))
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                (Ident («namespace».Short (implode (lit "v3"))))
                (App (Arith (ast.Mod RoundDown) IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))]))
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
                  [Ident («namespace».Short (implode (lit "v5")))])
                (Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
                      [Ident («namespace».Short (implode (lit "v5")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Ident («namespace».Short (implode (lit "v1")))]])))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
                [Ident («namespace».Short (implode (lit "v5")))])
              (If
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))])
                (If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) []])
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Ident («namespace».Short (implode (lit "v5")))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]))
                (Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
                      [Ident («namespace».Short (implode (lit "v5")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Ident («namespace».Short (implode (lit "v3")))]])))))))

/- HOL4: from_dataProg_env_18 = write «data_to_word_shiftvar» data_to_word_shiftvar_v from_dataProg_env_17 -/
def from_dataProg_env_18 : sem_env v :=
  write (implode (lit "data_to_word_shiftvar")) data_to_word_shiftvar_v from_dataProg_env_17

/- HOL4: data_to_word_wordshift64_on_32_v =
  Closure (merge_env from_dataProg_env_18 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v2»
       (App Opapp
          [Var (Short «data_to_word_list_seq»);
           If (App Equality [Var (Short «v3»); Con (SOME (Long «Ast» (Short «Ror»))) []])
             (Let (SOME «v1») (App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 64)])
                (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 32)])
                   (Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 33);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Or»)) [];
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                         Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 11)];
                                   Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 32); Var (Short «v1»)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                            Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 13)];
                                      Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 31);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Or»)) [];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                            Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 13)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 32); Var (Short «v1»)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                               Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 11)];
                                         Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]])
                   (Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 33);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Or»)) [];
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                         Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 13)];
                                   Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 64); Var (Short «v1»)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                            Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 11)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 32)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 31);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Or»)) [];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                            Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 11)];
                                      Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 64); Var (Short «v1»)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                               Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 13)];
                                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 32)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «[]»)) []]])))
             (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 32)])
                (Mat (Var (Short «v3»))
                   [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33);
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)]; Var (Short «v3»)];
                                 Lit (IntLit 13)]; Var (Short «v2»)]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31);
                              Con (SOME (Long «from_wordProg» (Short «Op»)))
                                [Con (SOME (Short «Or»)) [];
                                 Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                             Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 13)];
                                       Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 32); Var (Short «v2»)])
                                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                            (Lit (IntLit 0)) (Var (Short «k»)))];
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                                Var (Short «v3»)]; Lit (IntLit 11)]; Var (Short «v2»)];
                                       Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Or»)) [];
                              Con (SOME (Short «::»))
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                          Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 11)];
                                    Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 32); Var (Short «v2»)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))];
                                 Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                             Var (Short «v3»)]; Lit (IntLit 13)]; Var (Short «v2»)];
                                    Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31);
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                       Var (Short «v3»)]; Lit (IntLit 11)]; Var (Short «v2»)]];
                           Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33);
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Or»)) [];
                              Con (SOME (Short «::»))
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                          Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 11)];
                                    Let (SOME «k») (App (Arith Sub IntT) [Lit (IntLit 32); Var (Short «v2»)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))];
                                 Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                             Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 13)];
                                       Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31);
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                       Var (Short «v3»)]; Lit (IntLit 11)]; Var (Short «v2»)]];
                           Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Con (SOME (Short «[]»)) [])])
                (Mat (Var (Short «v3»))
                   [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31);
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                       Var (Short «v3»)]; Lit (IntLit 13)];
                                 Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 32)])
                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33);
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)]; Var (Short «v3»)];
                                 Lit (IntLit 11)];
                              Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 32)])
                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                   (Var (Short «k»)))]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                           Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 33);
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)]; Var (Short «v3»)];
                                 Lit (IntLit 11)];
                              Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 32)])
                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                   (Var (Short «k»)))]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 31);
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Lit (IntLit 32)];
                                       Var (Short «v3»)]; Lit (IntLit 11)]; Lit (IntLit 32)]];
                           Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Con (SOME (Short «[]»)) [])]))])) -/
def data_to_word_wordshift64_on_32_v : v :=
  Closure (merge_env from_dataProg_env_18 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
          If
            (App Equality
              [Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) []])
            (Let (some (implode (lit "v1")))
              (App (Arith (ast.Mod RoundDown) IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 64))])
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 33)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Or")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lsl")))))
                                              []],
                                        Lit (IntLit (int_of_num 11))],
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Lit (IntLit (int_of_num 32)), Ident («namespace».Short (implode (lit "v1")))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsr")))))
                                                  []],
                                            Lit (IntLit (int_of_num 13))],
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 31)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 13))],
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 32)),
                                              Ident («namespace».Short (implode (lit "v1")))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Lit (IntLit (int_of_num 32))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 11))],
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 33)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Or")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lsl")))))
                                              []],
                                        Lit (IntLit (int_of_num 13))],
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Lit (IntLit (int_of_num 64)), Ident («namespace».Short (implode (lit "v1")))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsr")))))
                                                  []],
                                            Lit (IntLit (int_of_num 11))],
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Lit (IntLit (int_of_num 32))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 31)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 11))],
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 64)),
                                              Ident («namespace».Short (implode (lit "v1")))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Lit (IntLit (int_of_num 32))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 13))],
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 32))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])))
            (If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 32))])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                            Lit (IntLit (int_of_num 32))],
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (IntLit (int_of_num 13))],
                                Ident («namespace».Short (implode (lit "v2")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Lit (IntLit (int_of_num 32))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 13))],
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Lit (IntLit (int_of_num 32)),
                                                  Ident («namespace».Short (implode (lit "v2")))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_shiftvar"))),
                                                            Lit (IntLit (int_of_num 32))],
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (IntLit (int_of_num 11))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 11))],
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 32)),
                                              Ident («namespace».Short (implode (lit "v2")))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Lit (IntLit (int_of_num 32))],
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (IntLit (int_of_num 13))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (IntLit (int_of_num 11))],
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Or")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Lit (IntLit (int_of_num 32))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 11))],
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 32)),
                                              Ident («namespace».Short (implode (lit "v2")))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Lit (IntLit (int_of_num 32))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 13))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (IntLit (int_of_num 11))],
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [])])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (int_of_num 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (IntLit (int_of_num 13))],
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 32))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                            Lit (IntLit (int_of_num 32))],
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (IntLit (int_of_num 11))],
                                Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 32))])
                                  (If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 33)),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                            Lit (IntLit (int_of_num 32))],
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (IntLit (int_of_num 11))],
                                Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 32))])
                                  (If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 31)),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Lit (IntLit (int_of_num 32))],
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (IntLit (int_of_num 11))],
                                    Lit (IntLit (int_of_num 32))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) [])]))]))

/- HOL4: from_dataProg_env_19 =
  write «data_to_word_wordshift64_on_32» data_to_word_wordshift64_on_32_v from_dataProg_env_18 -/
def from_dataProg_env_19 : sem_env v :=
  write (implode (lit "data_to_word_wordshift64_on_32")) data_to_word_wordshift64_on_32_v from_dataProg_env_18

/- HOL4: data_to_word_wordshiftvar64_on_32_v =
  Closure (merge_env from_dataProg_env_19 (merge_env from_wordProg_env_403 init_env)) «v1»
    (App Opapp
       [Var (Short «data_to_word_list_seq»);
        Con (SOME (Short «::»))
          [If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Ror»))) []])
             (Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 23);
                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «And»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)];
                          Con (SOME (Short «[]»)) []]]]])
             (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                [Con (SOME (Long «from_wordProg» (Short «If»)))
                   [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 21); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                    Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                    Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 23); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 64)]]];
                 Con (SOME (Long «from_wordProg» (Short «If»)))
                   [Con (SOME (Short «Lower»)) []; Lit (IntLit 23); Con (SOME (Short «Imm_1»)) [Lit (IntLit 64)];
                    Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                    App Opapp
                      [Var (Short «data_to_word_list_seq»);
                       App ListAppend
                         [If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Asr»))) []])
                            (Con (SOME (Short «[]»)) [])
                            (Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 11);
                                   Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 13);
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «[]»)) []]]);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 23); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)]];
                             Con (SOME (Short «[]»)) []]]]]]);
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «If»)))
                [Con (SOME (Short «Lower»)) []; Lit (IntLit 23); Con (SOME (Short «Imm_1»)) [Lit (IntLit 32)];
                 Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                 App Opapp
                   [Var (Short «data_to_word_list_seq»);
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp [Var (Short «data_to_word_wordshift64_on_32»); Var (Short «v1»)]; Lit (IntLit 32)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Move»)))
                            [Lit (IntLit 0);
                             Con (SOME (Short «::»))
                               [Con NONE [Lit (IntLit 11); Lit (IntLit 31)];
                                Con (SOME (Short «::»))
                                  [Con NONE [Lit (IntLit 13); Lit (IntLit 33)]; Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 23);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Sub»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 32)];
                                         Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 33);
                    If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Lsl»))) []])
                      (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                         [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                          Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                          Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]])
                      (Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Or»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                                Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                  [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                   Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                     [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Sub»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 31)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                            Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]])];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 31);
                       Mat (Var (Short «v1»))
                         [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Or»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                   [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                      [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                       Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                                         [Con (SOME (Short «Sub»)) [];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 31)];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]);
                          (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                           Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                             [Var (Short «v1»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                              Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]]);
                          (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                           Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                             [Var (Short «v1»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                              Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]]);
                          (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                             [Con (SOME (Short «Or»)) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                   [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 11)];
                                    Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                      [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                       Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                         [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                          Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 13)];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                                         [Con (SOME (Short «Sub»)) [];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 31)];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 23)];
                                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]])]];
                    Con (SOME (Short «[]»)) []]]]]]) -/
def data_to_word_wordshiftvar64_on_32_v : v :=
  Closure (merge_env from_dataProg_env_19 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
        Con (some («namespace».Short (implode (lit "::"))))
          [If
              (App Equality
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) []])
              (Con
                (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 23)),
                  Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                    [Con (some («namespace».Short (implode (lit "And")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Lit (IntLit (int_of_num 23))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 63))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                    [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 21)),
                      Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Skip_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 23)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 64))]]],
                  Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                    [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 23)),
                      Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 64))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Skip_1")))))
                        [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                          App ListAppend
                            [If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Asr")))))
                                      []])
                                (Con (some («namespace».Short (implode (lit "[]")))) [])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Assign")))))
                                      [Lit (IntLit (int_of_num 11)),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [Lit (IntLit (int_of_num 13)),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [Lit (IntLit (int_of_num 23)),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 63))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                  [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 23)),
                    Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 32))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1")))))
                      [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_wordshift64_on_32"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Lit (IntLit (int_of_num 32))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Move")))))
                                  [Lit (IntLit (int_of_num 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none [Lit (IntLit (int_of_num 11)), Lit (IntLit (int_of_num 31))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none [Lit (IntLit (int_of_num 13)), Lit (IntLit (int_of_num 33))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Assign")))))
                                      [Lit (IntLit (int_of_num 23)),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 23))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 32))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 33)),
                        If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                                []])
                          (Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Shift_2")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 13))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 23))]])
                          (Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 13))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 23))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Shift_2")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsl")))))
                                            [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Shift_2")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Lsl")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 11))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 1))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 31))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 23))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 31)),
                            Mat (Ident («namespace».Short (implode (lit "v1"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsl")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Shift_2")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Lsl")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 11))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 23))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Shift_2")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsr")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 13))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 31))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Lit (IntLit (int_of_num 23))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 11))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 23))]]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 11))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 23))]]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ror")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Shift_2")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Lsr")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 11))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 23))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Shift_2")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsl")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsl")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 13))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 31))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Lit (IntLit (int_of_num 23))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]])

/- HOL4: from_dataProg_env_20 =
  write «data_to_word_wordshiftvar64_on_32» data_to_word_wordshiftvar64_on_32_v from_dataProg_env_19 -/
def from_dataProg_env_20 : sem_env v :=
  write (implode (lit "data_to_word_wordshiftvar64_on_32")) data_to_word_wordshiftvar64_on_32_v from_dataProg_env_19

/- HOL4: data_to_word_wordshiftvar64_v =
  Closure (merge_env from_dataProg_env_20 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
         Con (SOME (Long «from_wordProg» (Short «If»)))
           [Con (SOME (Short «Lower»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Lit (IntLit 64)];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                 [Var (Short «v1»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                  Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)]]];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Asr»))) []])
                 (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Asr»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)]])
                 (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)])]]);
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
         Con (SOME (Long «from_wordProg» (Short «If»)))
           [Con (SOME (Short «Lower»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Lit (IntLit 64)];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                 [Var (Short «v1»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                  Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)]]];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Asr»))) []])
                 (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Asr»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)]])
                 (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)])]]);
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
         Con (SOME (Long «from_wordProg» (Short «If»)))
           [Con (SOME (Short «Lower»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Lit (IntLit 64)];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                 [Var (Short «v1»); Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                  Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)]]];
            Con (SOME (Long «from_wordProg» (Short «Assign»)))
              [Lit (IntLit 3);
               If (App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Asr»))) []])
                 (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Asr»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)]])
                 (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)])]]);
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
         Con (SOME (Long «from_wordProg» (Short «Assign»)))
           [Lit (IntLit 3);
            Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
              [Con (SOME (Long «Ast» (Short «Ror»))) [];
               Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
               Con (SOME (Long «from_wordProg» (Short «Op»)))
                 [Con (SOME (Short «And»)) [];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 63)];
                        Con (SOME (Short «[]»)) []]]]]])]) -/
def data_to_word_wordshiftvar64_v : v :=
  Closure (merge_env from_dataProg_env_20 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 5)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 64))],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 3))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 5))]]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                          []])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 3))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 63))]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))])]]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 5)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 64))],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 3))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 5))]]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                          []])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 3))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 63))]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))])]]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 5)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 64))],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 3))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [Lit (IntLit (int_of_num 5))]]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Lit (IntLit (int_of_num 3)),
                  If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                          []])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [Lit (IntLit (int_of_num 3))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 63))]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))])]]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
            [Lit (IntLit (int_of_num 3)),
              Con
                (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Var_1")))))
                    [Lit (IntLit (int_of_num 3))],
                  Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                    [Con (some («namespace».Short (implode (lit "And")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Lit (IntLit (int_of_num 5))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 63))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])

/- HOL4: from_dataProg_env_21 = write «data_to_word_wordshiftvar64» data_to_word_wordshiftvar64_v from_dataProg_env_20 -/
def from_dataProg_env_21 : sem_env v :=
  write (implode (lit "data_to_word_wordshiftvar64")) data_to_word_wordshiftvar64_v from_dataProg_env_20

/- HOL4: data_to_word_shiftw8_v =
  Closure (merge_env from_dataProg_env_21 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v4»
       (Fun «v2»
          (Fun «v3»
             (Mat (Var (Short «v4»))
                [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                  Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                       [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                        Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                          [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v2»);
                           Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                             [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 9)])
                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                   (Var (Short «k»)))]]; Var (Short «v3»)];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                       [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 9)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»)))]]);
                 (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                  Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                       [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                        Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                          [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v2»);
                           Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]; Var (Short «v3»)];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]);
                 (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                  Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                    [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                     Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                       [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                        Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                          [Con (SOME (Long «Ast» (Short «Asr»))) [];
                           Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                             [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v2»);
                              Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 9)])
                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (Var (Short «k»)))]]; Var (Short «v3»)];
                        Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                          [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 8)])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»)))]];
                     Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]);
                 (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                  Con (SOME (Long «from_wordProg» (Short «Op»)))
                    [Con (SOME (Short «Or»)) [];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                          [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                           Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                             [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                              Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v2»);
                                 Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                              Var (Short «v3»)]; Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                             [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                              Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                 Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                   [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v2»);
                                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                      [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 9)])
                                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                            (Lit (IntLit 0)) (Var (Short «k»)))]];
                                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                                   [Con (SOME (Short «Sub»)) [];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 8)];
                                       Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                              Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 9)])
                                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (Var (Short «k»)))]]; Con (SOME (Short «[]»)) []]]])])))) -/
def data_to_word_shiftw8_v : v :=
  Closure (merge_env from_dataProg_env_21 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Shift_2")))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                              [],
                            Ident («namespace».Short (implode (lit "v2"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Let (some (implode (lit "k")))
                                  (App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 9))])
                                  (If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 9))])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Shift_2")))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                              [],
                            Ident («namespace».Short (implode (lit "v2"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (int_of_num 1))]],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 1))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
                Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Shift_2")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Shift_2")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Shift_2")))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Shift_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v2"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 9))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))]],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 1))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
                Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Shift_2")))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Shift_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Shift_2")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lsr")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v2"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 1))]],
                                Ident («namespace».Short (implode (lit "v3")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (int_of_num 1))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Shift_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Shift_2")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lsl")))))
                                      [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lsl")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v2"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 9))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 8))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 9))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0)))
                                        (Ident («namespace».Short (implode (lit "k")))))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])]))))

/- HOL4: from_dataProg_env_22 = write «data_to_word_shiftw8» data_to_word_shiftw8_v from_dataProg_env_21 -/
def from_dataProg_env_22 : sem_env v :=
  write (implode (lit "data_to_word_shiftw8")) data_to_word_shiftw8_v from_dataProg_env_21

/- HOL4: data_to_word_loadword64_v =
  Closure (merge_env from_dataProg_env_22 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Long «from_wordProg» (Short «Assign»)))
             [Var (Short «v2»);
              Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                [Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «Add»)) [];
                    Con (SOME (Short «::»))
                      [App Opapp [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)]; Var (Short «v3»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                            [App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]]))) -/
def data_to_word_loadword64_v : v :=
  Closure (merge_env from_dataProg_env_22 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
          [Ident («namespace».Short (implode (lit "v2"))),
            Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Load_1")))))
              [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_bytes")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v1")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]])))

/- HOL4: from_dataProg_env_23 = write «data_to_word_loadword64» data_to_word_loadword64_v from_dataProg_env_22 -/
def from_dataProg_env_23 : sem_env v :=
  write (implode (lit "data_to_word_loadword64")) data_to_word_loadword64_v from_dataProg_env_22

/- HOL4: data_to_word_writeword64_v =
  Closure (merge_env from_dataProg_env_23 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 1);
                       Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                         [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]; Var (Short «v4»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 3); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]; Lit (IntLit 3)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) [];
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Add»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                              [App (Arith Mul IntT)
                                                 [Lit (IntLit 2);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]]; Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                              [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                 [Con (SOME (Short «Sub»)) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                          [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                                                        Con (SOME (Short «[]»)) []]]];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                 [Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App Opapp
                                                          [Var
                                                             (Long «from_stackProg» (Short «data_to_word_shift_length»));
                                                           Var (Short «v1»)];
                                                        App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v1»)]]])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]]])))) -/
def data_to_word_writeword64_v : v :=
  Closure (merge_env from_dataProg_env_23 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 1)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Lookup")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Nextfree")))))
                            []]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Store_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 3)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Store_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 1))],
                                  Lit (IntLit (int_of_num 3))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Set_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Nextfree")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Op")))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [App (Arith ast.Mul IntT)
                                                        [Lit (IntLit (int_of_num 2)),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                  Ident («namespace».Short (implode (lit "v1")))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsl")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Lit (IntLit (int_of_num 1))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Lookup")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_stackProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Currheap")))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Let (some (implode (lit "k")))
                                                            (App (Arith ast.Sub IntT)
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_stackProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_shift_length")))),
                                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_shift")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]]])
                                                            (If
                                                              (App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "k"))),
                                                                  Lit (IntLit (int_of_num 0))])
                                                              (Lit (IntLit (int_of_num 0)))
                                                              (Ident («namespace».Short (implode (lit "k")))))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]))))

/- HOL4: from_dataProg_env_24 = write «data_to_word_writeword64» data_to_word_writeword64_v from_dataProg_env_23 -/
def from_dataProg_env_24 : sem_env v :=
  write (implode (lit "data_to_word_writeword64")) data_to_word_writeword64_v from_dataProg_env_23

/- HOL4: data_to_word_loadbignum_v =
  Closure (merge_env from_dataProg_env_24 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Var (Short «v4»);
                       App Opapp [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)]; Var (Short «v3»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Var (Short «v2»);
                          Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                            [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v4»)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Var (Short «v4»);
                             Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                               [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v4»)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                           [App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def data_to_word_loadbignum_v : v :=
  Closure (merge_env from_dataProg_env_24 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Ident («namespace».Short (implode (lit "v4"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v3")))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Load_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v4")))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Load_1")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Op")))))
                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Ident («namespace».Short (implode (lit "v4")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                          Ident («namespace».Short (implode (lit "v1")))]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: from_dataProg_env_25 = write «data_to_word_loadbignum» data_to_word_loadbignum_v from_dataProg_env_24 -/
def from_dataProg_env_25 : sem_env v :=
  write (implode (lit "data_to_word_loadbignum")) data_to_word_loadbignum_v from_dataProg_env_24

/- HOL4: data_to_word_smallnum_v =
  Closure (merge_env from_dataProg_env_25 (merge_env from_wordProg_env_403 init_env)) «v1»
    (App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]) -/
def data_to_word_smallnum_v : v :=
  Closure (merge_env from_dataProg_env_25 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_dataProg_env_26 = write «data_to_word_smallnum» data_to_word_smallnum_v from_dataProg_env_25 -/
def from_dataProg_env_26 : sem_env v :=
  write (implode (lit "data_to_word_smallnum")) data_to_word_smallnum_v from_dataProg_env_25

/- HOL4: data_to_word_memeqlist_v =
  Recclosure (merge_env from_dataProg_env_26 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_memeqlist»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],
                Con (SOME (Long «from_wordProg» (Short «Assign»)))
                  [Lit (IntLit 1); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                     [Lit (IntLit 5);
                      Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                        [Con (SOME (Long «from_wordProg» (Short «Op»)))
                           [Con (SOME (Short «Add»)) [];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)];
                                  Con (SOME (Short «[]»)) []]]]]];
                   Con (SOME (Long «from_wordProg» (Short «If»)))
                     [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Var (Short «v2»)];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «data_to_word_memeqlist»); Var (Short «v4»)];
                            App (Arith Add IntT)
                              [Var (Short «v3»);
                               App Opapp
                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                  App Opapp
                                    [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                     Var (Short «v4»)]]]]; Var (Short «v1»)];
                      Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []]])])))] «data_to_word_memeqlist» -/
def data_to_word_memeqlist_v : v :=
  Recclosure (merge_env from_dataProg_env_26 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_memeqlist"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 1)),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 2))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 5)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Load_1")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Const_2")))))
                                            [Ident («namespace».Short (implode (lit "v3")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                        [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 5)),
                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                            [Ident («namespace».Short (implode (lit "v2")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_memeqlist"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                              Ident («namespace».Short (implode (lit "v4")))]]]],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            []]])])))]
    (implode (lit "data_to_word_memeqlist"))

/- HOL4: from_dataProg_env_27 = write «data_to_word_memeqlist» data_to_word_memeqlist_v from_dataProg_env_26 -/
def from_dataProg_env_27 : sem_env v :=
  write (implode (lit "data_to_word_memeqlist")) data_to_word_memeqlist_v from_dataProg_env_26

/- HOL4: data_to_word_smalldivmod_v =
  Closure (merge_env from_dataProg_env_27 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [Var (Short «data_to_word_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                   [Con (SOME (Short «Arith»))
                      [Con (SOME (Short «Idiv»))
                         [Lit (IntLit 1); Lit (IntLit 3);
                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                      [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 3); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                       Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                       App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 5);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Xor»)) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                  [Con (SOME (Short «Less_1»)) []; Lit (IntLit 5);
                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                   If (Var (Short «v1»))
                                     (Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 3);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Add»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]];
                                                  Con (SOME (Short «[]»)) []]]]])
                                     (Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Sub»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                                  Con (SOME (Short «[]»)) []]]]]);
                                   Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []]; Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «[]»)) []]]]))) -/
def data_to_word_smalldivmod_v : v :=
  Closure (merge_env from_dataProg_env_27 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Inst_1")))))
                  [Con (some («namespace».Short (implode (lit "Arith"))))
                      [Con (some («namespace».Short (implode (lit "Idiv"))))
                          [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 3)),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v3")))]]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                      [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 3)),
                        Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Skip_1")))))
                          [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 5)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v3")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                        Lit (IntLit (int_of_num 5)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 0))],
                                        If (Ident («namespace».Short (implode (lit "v1"))))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 3)),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 1)),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Skip_1")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])))

/- HOL4: from_dataProg_env_28 = write «data_to_word_smalldivmod» data_to_word_smalldivmod_v from_dataProg_env_27 -/
def from_dataProg_env_28 : sem_env v :=
  write (implode (lit "data_to_word_smalldivmod")) data_to_word_smalldivmod_v from_dataProg_env_27

/- HOL4: data_to_word_lookup_mem_v =
  Closure (merge_env from_dataProg_env_28 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v2»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],
            Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Lit (IntLit 0)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def data_to_word_lookup_mem_v : v :=
  Closure (merge_env from_dataProg_env_28 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con none
              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_dataProg_env_29 = write «data_to_word_lookup_mem» data_to_word_lookup_mem_v from_dataProg_env_28 -/
def from_dataProg_env_29 : sem_env v :=
  write (implode (lit "data_to_word_lookup_mem")) data_to_word_lookup_mem_v from_dataProg_env_28

/- HOL4: data_to_word_write_bytes_v =
  Recclosure (merge_env from_dataProg_env_29 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_write_bytes»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [If
                     (App Equality
                        [App Opapp
                           [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                            Var (Short «v4»)]; Con (SOME (Long «from_labProg» (Short «Arch32»))) []])
                     (Let (SOME «x»)
                        (App (FromTo (WordT W64) IntT)
                           [App (Arith (Shift Lsr) (WordT W64))
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «byte_bytes_to_word»);
                                              App Opapp
                                                [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                 Con (SOME (Long «from_labProg» (Short «Arch32»))) []]];
                                           Lit (Word64 0w)]; Var (Short «v3»)];
                                     App (Arith (Shift Lsl) (WordT W64))
                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]];
                                  App Opapp
                                    [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefbe»));
                                     Var (Short «v4»)]]; Lit (Word64 32w)]])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 2147483648)]) (Var (Short «x»))
                           (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 4294967296)])))
                     (Let (SOME «x»)
                        (App (FromTo (WordT W64) IntT)
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «byte_bytes_to_word_1»);
                                           App Opapp
                                             [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                              App Opapp
                                                [Var
                                                   (Long «from_labProg»
                                                      (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                 Var (Short «v4»)]]]; Lit (Word64 0w)]; Var (Short «v3»)];
                                  App (FromTo IntT (WordT W64)) [Var (Short «v2»)]];
                               App Opapp
                                 [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefbe»));
                                  Var (Short «v4»)]]])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)])
                           (Var (Short «x»)) (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)])));
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «data_to_word_write_bytes»); Var (Short «v4»)];
                         App Opapp
                           [App Opapp
                              [Var (Short «list_drop»);
                               App Opapp
                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                  App Opapp
                                    [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                     Var (Short «v4»)]]]; Var (Short «v3»)]]; Var (Short «v1»)]])])))]
    «data_to_word_write_bytes» -/
def data_to_word_write_bytes_v : v :=
  Recclosure (merge_env from_dataProg_env_29 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_write_bytes"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [If
                        (App Equality
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short
                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Arch32")))))
                              []])
                        (Let (some (implode (lit "x")))
                          (App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "byte_bytes_to_word"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Arch32")))))
                                                            []]],
                                                  Lit (Word64 (n2w 0))],
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))]],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldefbe")))),
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  Lit (Word64 (n2w 32))]])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 2147483648))])
                            (Ident («namespace».Short (implode (lit "x"))))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 4294967296))])))
                        (Let (some (implode (lit "x")))
                          (App (FromTo (WordT W64) IntT)
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "byte_bytes_to_word_1"))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                          Ident («namespace».Short (implode (lit "v4")))]]],
                                              Lit (Word64 (n2w 0))],
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefbe")))),
                                      Ident («namespace».Short (implode (lit "v4")))]]])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "x"))),
                                Lit (IntLit (int_of_num 9223372036854775808))])
                            (Ident («namespace».Short (implode (lit "x"))))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "x"))),
                                Lit (IntLit (int_of_num 18446744073709551616))]))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_write_bytes"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "list_drop"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                              Ident («namespace».Short (implode (lit "v4")))]]],
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Ident («namespace».Short (implode (lit "v1")))]])])))]
    (implode (lit "data_to_word_write_bytes"))

/- HOL4: from_dataProg_env_30 = write «data_to_word_write_bytes» data_to_word_write_bytes_v from_dataProg_env_29 -/
def from_dataProg_env_30 : sem_env v :=
  write (implode (lit "data_to_word_write_bytes")) data_to_word_write_bytes_v from_dataProg_env_29

/- HOL4: backend_common_is_exn_tag_v =
  Closure (merge_env from_dataProg_env_30 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit 10); Var (Short «v1»)])
       (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)])) -/
def backend_common_is_exn_tag_v : v :=
  Closure (merge_env from_dataProg_env_30 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Log Andalso
      (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 10)), Ident («namespace».Short (implode (lit "v1")))])
      (App (Test ast.Equal IntT)
        [App (Arith (ast.Mod RoundDown) IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
          Lit (IntLit (int_of_num 0))]))

/- HOL4: from_dataProg_env_31 = write «backend_common_is_exn_tag» backend_common_is_exn_tag_v from_dataProg_env_30 -/
def from_dataProg_env_31 : sem_env v :=
  write (implode (lit "backend_common_is_exn_tag")) backend_common_is_exn_tag_v from_dataProg_env_30

/- HOL4: data_to_word_make_ptr_v =
  Closure (merge_env from_dataProg_env_31 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v4»
          (Fun «v2»
             (App Opapp
                [App Opapp
                   [Var (Short «int_bitwise_int_or»);
                    App (Arith Mul IntT)
                      [Var (Short «v3»);
                       App Opapp
                         [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                          Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [App Opapp
                                  [Var (Long «from_stackProg» (Short «data_to_word_shift_length»)); Var (Short «v1»)];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v1»)]]])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]]; Lit (IntLit 1)])))) -/
def data_to_word_make_ptr_v : v :=
  Closure (merge_env from_dataProg_env_31 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v2"))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
                  App (Arith ast.Mul IntT)
                    [Ident («namespace».Short (implode (lit "v3"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "data_to_word_shift_length")))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_shift")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v1")))]]])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]],
              Lit (IntLit (int_of_num 1))]))))

/- HOL4: from_dataProg_env_32 = write «data_to_word_make_ptr» data_to_word_make_ptr_v from_dataProg_env_31 -/
def from_dataProg_env_32 : sem_env v :=
  write (implode (lit "data_to_word_make_ptr")) data_to_word_make_ptr_v from_dataProg_env_31

/- HOL4: data_to_word_make_byte_header_v =
  Closure (merge_env from_dataProg_env_32 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v2»
       (Fun «v4»
          (Let (SOME «v1») (If (Var (Short «v2»)) (Lit (IntLit 7)) (Lit (IntLit 23)))
             (If
                (App Equality
                   [App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                       Var (Short «v3»)]; Con (SOME (Long «from_labProg» (Short «Arch32»))) []])
                (App (Arith Add IntT)
                   [App (Arith Mul IntT)
                      [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 4)];
                       App Opapp
                         [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                          Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v3»)]]; Lit (IntLit 2)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                   Var (Short «v3»)]])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]; Var (Short «v1»)])
                (App (Arith Add IntT)
                   [App (Arith Mul IntT)
                      [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 8)];
                       App Opapp
                         [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                          Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v3»)]]; Lit (IntLit 3)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                   Var (Short «v3»)]])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]; Var (Short «v1»)]))))) -/
def data_to_word_make_byte_header_v : v :=
  Closure (merge_env from_dataProg_env_32 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (If (Ident («namespace».Short (implode (lit "v2")))) (Lit (IntLit (int_of_num 7)))
            (Lit (IntLit (int_of_num 23))))
          (If
            (App Equality
              [App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Arch32")))))
                  []])
            (App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 4))],
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                            Ident («namespace».Short (implode (lit "v3")))]],
                                    Lit (IntLit (int_of_num 2))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                  Ident («namespace».Short (implode (lit "v3")))]])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                Ident («namespace».Short (implode (lit "v1")))])
            (App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 8))],
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                            Ident («namespace».Short (implode (lit "v3")))]],
                                    Lit (IntLit (int_of_num 3))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                  Ident («namespace».Short (implode (lit "v3")))]])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]],
                Ident («namespace».Short (implode (lit "v1")))])))))

/- HOL4: from_dataProg_env_33 =
  write «data_to_word_make_byte_header» data_to_word_make_byte_header_v from_dataProg_env_32 -/
def from_dataProg_env_33 : sem_env v :=
  write (implode (lit "data_to_word_make_byte_header")) data_to_word_make_byte_header_v from_dataProg_env_32

/- HOL4: rich_list_replicate_3_v =
  Recclosure (merge_env from_dataProg_env_33 (merge_env from_wordProg_env_403 init_env))
    [(«rich_list_replicate_3»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [Var (Short «rich_list_replicate_3»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; Var (Short «v2»)]])))] «rich_list_replicate_3» -/
def rich_list_replicate_3_v : v :=
  Recclosure (merge_env from_dataProg_env_33 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "rich_list_replicate_3"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Short (implode (lit "[]")))) [])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_replicate_3"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "rich_list_replicate_3"))

/- HOL4: from_dataProg_env_34 = write «rich_list_replicate_3» rich_list_replicate_3_v from_dataProg_env_33 -/
def from_dataProg_env_34 : sem_env v :=
  write (implode (lit "rich_list_replicate_3")) rich_list_replicate_3_v from_dataProg_env_33

/- HOL4: NUM word64_tag data_to_word_word64_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_dataProg_env_34 (merge_env from_wordProg_env_403 init_env))
      (Lit (IntLit 11)) (build_state (refs ++ refs') po') data_to_word_word64_tag_v ∧
    (no_change_refs (Lit (IntLit 11)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def data_to_word_word64_tag_v : v := (HOL.Aux.specPick fun x => NUM word64_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_dataProg_env_34 (merge_env from_wordProg_env_403 init_env))
          (Lit (IntLit (int_of_num 11))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 11))) → refs' = [])).val

/- HOL4: from_dataProg_env_35 = write «data_to_word_word64_tag» data_to_word_word64_tag_v from_dataProg_env_34 -/
def from_dataProg_env_35 : sem_env v :=
  write (implode (lit "data_to_word_word64_tag")) data_to_word_word64_tag_v from_dataProg_env_34

/- HOL4: data_to_word_part_to_words_v =
  Closure (merge_env from_dataProg_env_35 (merge_env from_wordProg_env_403 init_env)) «v28»
    (Fun «v29»
       (Fun «v31»
          (Fun «v30»
             (Mat (Var (Short «v31»))
                [(Pcon (SOME (Long «explorerProg» (Short «Con_1»))) [Pvar «v3»; Pvar «v2»],
                  If
                    (Log Andalso (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v2»)])
                       (App (Arith Not BoolT) [App Opapp [Var (Short «backend_common_is_exn_tag»); Var (Short «v3»)]]))
                    (If
                       (App (Test (Compare Gt) IntT)
                          [App (Arith (Div RoundDown) IntT)
                             [App Opapp
                                [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                 App Opapp
                                   [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                    App Opapp
                                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                       Var (Short «v28»)]]]; Lit (IntLit 4)]; Var (Short «v3»)])
                       (Con (SOME (Short «Some»))
                          [Con NONE
                             [Con NONE
                                [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                 App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]])
                       (Con (SOME (Short «None»)) []))
                    (Mat
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v28»)];
                              App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v3»)]];
                           App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [Con NONE
                                 [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                  App (Arith Add IntT)
                                    [App (Arith Mul IntT)
                                       [Var (Short «v30»);
                                        App Opapp
                                          [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                           Let (SOME «k»)
                                             (App (Arith Sub IntT)
                                                [App Opapp
                                                   [Var (Long «from_stackProg» (Short «data_to_word_shift_length»));
                                                    Var (Short «v28»)];
                                                 App Opapp
                                                   [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                    App Opapp
                                                      [Var
                                                         (Long «from_labProg»
                                                            (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                       Var (Short «v28»)]]])
                                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                (Lit (IntLit 0)) (Var (Short «k»)))]];
                                     App Opapp
                                       [App Opapp
                                          [Var (Short «int_bitwise_int_or»);
                                           App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «data_to_word_ptr_bits»); Var (Short «v28»)];
                                                 Var (Short «v3»)];
                                              App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]]];
                                        Lit (IntLit 1)]]];
                               Con (SOME (Short «::»))
                                 [Con NONE
                                    [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v1»)];
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        App Opapp [Var (Short «data_to_word_lookup_mem»); Var (Short «v29»)]];
                                     Var (Short «v2»)]]]])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Int_1»))) [Pvar «v15»],
                  If
                    (Log Andalso
                       (App (Test (Compare Leq) IntT)
                          [App (Arith Sub IntT)
                             [Lit (IntLit 0);
                              App (Arith (Div RoundDown) IntT)
                                [App Opapp
                                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                    App Opapp
                                      [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                       App Opapp
                                         [Var
                                            (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                          Var (Short «v28»)]]]; Lit (IntLit 4)]]; Var (Short «v15»)])
                       (App (Test (Compare Lt) IntT)
                          [Var (Short «v15»);
                           App (Arith (Div RoundDown) IntT)
                             [App Opapp
                                [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                 App Opapp
                                   [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                    App Opapp
                                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                       Var (Short «v28»)]]]; Lit (IntLit 4)]]))
                    (Con (SOME (Short «Some»))
                       [Con NONE
                          [Con NONE
                             [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                              App Opapp [Var (Short «data_to_word_smallnum»); Var (Short «v15»)]];
                           Con (SOME (Short «[]»)) []]])
                    (Let (SOME «v8»)
                       (If
                          (App Equality
                             [App Opapp
                                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                 Var (Short «v28»)]; Con (SOME (Long «from_labProg» (Short «Arch32»))) []])
                          (Let (SOME «v11») (App Opapp [Var (Short «multiword_i2mw»); Var (Short «v15»)])
                             (Mat (Var (Short «v11»))
                                [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                  Con NONE
                                    [Var (Short «v10»);
                                     App Opapp
                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «integer_word_w2i»)];
                                        Var (Short «v9»)]])]))
                          (Let (SOME «v14») (App Opapp [Var (Short «multiword_i2mw_1»); Var (Short «v15»)])
                             (Mat (Var (Short «v14»))
                                [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                  Con NONE
                                    [Var (Short «v13»);
                                     App Opapp
                                       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «integer_word_w2i_1»)];
                                        Var (Short «v12»)]])])))
                       (Mat (Var (Short «v8»))
                          [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                            Mat
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v28»)];
                                     If (Var (Short «v7»)) (Lit (IntLit 7)) (Lit (IntLit 3))];
                                  App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]])
                              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                               (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                Con (SOME (Short «Some»))
                                  [Con NONE
                                     [Con NONE
                                        [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                         App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «data_to_word_make_ptr»); Var (Short «v28»)];
                                                  Var (Short «v30»)]; Lit (IntLit 0)];
                                            App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                                      Con (SOME (Short «::»))
                                        [Con NONE
                                           [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                            Var (Short «v5»)];
                                         App Opapp
                                           [App Opapp
                                              [Var (Long «List» (Short «map»));
                                               Fun «v4»
                                                 (Con NONE
                                                    [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                     Var (Short «v4»)])]; Var (Short «v6»)]]]])])])));
                 (Pcon (SOME (Long «explorerProg» (Short «Str»))) [Pvar «v23»],
                  Let (SOME «v21»)
                    (App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           Fun «v22» (App (FromTo IntT (WordT W8)) [App (FromTo CharT IntT) [Var (Short «v22»)]])];
                        App Explode [Var (Short «v23»)]])
                    (Let (SOME «v20») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v21»)])
                       (Let (SOME «v19»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «data_to_word_make_byte_header»); Var (Short «v28»)];
                                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v20»)])
                          (Let (SOME «v18»)
                             (If
                                (App (Test Equal IntT)
                                   [App Opapp
                                      [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                       App Opapp
                                         [Var
                                            (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                          Var (Short «v28»)]]; Lit (IntLit 32)])
                                (App (Arith Add IntT)
                                   [App (Arith (Div RoundDown) IntT) [Var (Short «v20»); Lit (IntLit 4)];
                                    Lit (IntLit 1)])
                                (App (Arith Add IntT)
                                   [App (Arith (Div RoundDown) IntT) [Var (Short «v20»); Lit (IntLit 8)];
                                    Lit (IntLit 1)]))
                             (Let (SOME «v17»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_write_bytes»); Var (Short «v28»)];
                                       Var (Short «v21»)];
                                    App Opapp
                                      [App Opapp [Var (Short «rich_list_replicate_3»); Var (Short «v18»)];
                                       Lit (IntLit 0)]])
                                (If
                                   (Log Andalso
                                      (App (Test (Compare Gt) IntT)
                                         [App Opapp
                                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                             Let (SOME «k»)
                                               (App (Arith Sub IntT)
                                                  [App Opapp
                                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                      App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                         Var (Short «v28»)]]; Lit (IntLit 4)])
                                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                  (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v18»)])
                                      (App (Test (Compare Gt) IntT)
                                         [App Opapp
                                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                             App Opapp
                                               [Var
                                                  (Long «from_labProg»
                                                     (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                Var (Short «v28»)]]; Var (Short «v18»)]))
                                   (Con (SOME (Short «Some»))
                                      [Con NONE
                                         [Con NONE
                                            [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «data_to_word_make_ptr»); Var (Short «v28»)];
                                                      Var (Short «v30»)]; Lit (IntLit 0)]; Var (Short «v18»)]];
                                          Con (SOME (Short «::»))
                                            [Con NONE
                                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                Var (Short «v19»)];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Long «List» (Short «map»));
                                                   Fun «v16»
                                                     (Con NONE
                                                        [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                                         Var (Short «v16»)])]; Var (Short «v17»)]]]])
                                   (Con (SOME (Short «None»)) [])))))));
                 (Pcon (SOME (Long «explorerProg» (Short «W64»))) [Pvar «v27»],
                  Let (SOME «v26»)
                    (If
                       (App Equality
                          [App Opapp
                             [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                              Var (Short «v28»)]; Con (SOME (Long «from_labProg» (Short «Arch32»))) []])
                       (Con (SOME (Short «::»))
                          [App (Arith (Div RoundDown) IntT)
                             [App (FromTo (WordT W64) IntT) [Var (Short «v27»)]; Lit (IntLit 4294967296)];
                           Con (SOME (Short «::»))
                             [App (Arith (Mod RoundDown) IntT)
                                [App (FromTo (WordT W64) IntT) [Var (Short «v27»)]; Lit (IntLit 4294967296)];
                              Con (SOME (Short «[]»)) []]])
                       (Con (SOME (Short «::»))
                          [App (FromTo (WordT W64) IntT) [Var (Short «v27»)]; Con (SOME (Short «[]»)) []]))
                    (Mat
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v28»)];
                              Var (Short «data_to_word_word64_tag»)];
                           App Opapp [Var (Long «List» (Short «length»)); Var (Short «v26»)]])
                       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «Some»)) [Pvar «v25»],
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [Con NONE
                                 [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                  App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «data_to_word_make_ptr»); Var (Short «v28»)];
                                           Var (Short «v30»)]; Lit (IntLit 0)];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v26»)]]];
                               Con (SOME (Short «::»))
                                 [Con NONE
                                    [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Var (Short «v25»)];
                                  App Opapp
                                    [App Opapp
                                       [Var (Long «List» (Short «map»));
                                        Fun «v24»
                                          (Con NONE
                                             [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                              Var (Short «v24»)])]; Var (Short «v26»)]]]])]))])))) -/
def data_to_word_part_to_words_v : v :=
  Closure (merge_env from_dataProg_env_35 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v28"))
    (Fun (implode (lit "v29"))
      (Fun (implode (lit "v31"))
        (Fun (implode (lit "v30"))
          (Mat (Ident («namespace».Short (implode (lit "v31"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con_1")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                If
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                        Ident («namespace».Short (implode (lit "v2")))])
                    (App (Arith ast.Not BoolT)
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_is_exn_tag"))),
                            Ident («namespace».Short (implode (lit "v3")))]]))
                  (If
                    (App (Test (Compare Gt) IntT)
                      [App (Arith (ast.Div RoundDown) IntT)
                          [App Opapp
                              [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v28")))]]],
                            Lit (IntLit (int_of_num 4))],
                        Ident («namespace».Short (implode (lit "v3")))])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Con none
                              [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v3")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                    (Con (some («namespace».Short (implode (lit "None")))) []))
                  (Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                Ident («namespace».Short (implode (lit "v28")))],
                            App (Arith ast.Mul IntT)
                              [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v3")))]],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v2")))]])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [Con none
                                  [App (Test (Compare Leq) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (Arith ast.Add IntT)
                                      [App (Arith ast.Mul IntT)
                                          [Ident («namespace».Short (implode (lit "v30"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "exp"))),
                                                    Lit (IntLit (int_of_num 2))],
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_stackProg"))
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_shift_length")))),
                                                          Ident («namespace».Short (implode (lit "v28")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_shift")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                              Ident («namespace».Short (implode (lit "v28")))]]])
                                                  (If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))]],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_ptr_bits"))),
                                                            Ident («namespace».Short (implode (lit "v28")))],
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "length")))),
                                                        Ident («namespace».Short (implode (lit "v2")))]]],
                                            Lit (IntLit (int_of_num 1))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_lookup_mem"))),
                                                Ident («namespace».Short (implode (lit "v29")))]],
                                        Ident («namespace».Short (implode (lit "v2")))]]]])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                  [Pvar (implode (lit "v15"))],
                If
                  (Log Andalso
                    (App (Test (Compare Leq) IntT)
                      [App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)),
                            App (Arith (ast.Div RoundDown) IntT)
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                            Ident («namespace».Short (implode (lit "v28")))]]],
                                Lit (IntLit (int_of_num 4))]],
                        Ident («namespace».Short (implode (lit "v15")))])
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v15"))),
                        App (Arith (ast.Div RoundDown) IntT)
                          [App Opapp
                              [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v28")))]]],
                            Lit (IntLit (int_of_num 4))]]))
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Con none
                            [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_smallnum"))),
                                  Ident («namespace».Short (implode (lit "v15")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                  (Let (some (implode (lit "v8")))
                    (If
                      (App Equality
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Arch32")))))
                            []])
                      (Let (some (implode (lit "v11")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "multiword_i2mw"))),
                            Ident («namespace».Short (implode (lit "v15")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Ident («namespace».Short (implode (lit "integer_word_w2i")))],
                                      Ident («namespace».Short (implode (lit "v9")))]])]))
                      (Let (some (implode (lit "v14")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "multiword_i2mw_1"))),
                            Ident («namespace».Short (implode (lit "v15")))])
                        (Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Ident («namespace».Short (implode (lit "integer_word_w2i_1")))],
                                      Ident («namespace».Short (implode (lit "v12")))]])])))
                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    If (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 7)))
                                      (Lit (IntLit (int_of_num 3)))],
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v6")))]])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con none
                                          [App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_make_ptr"))),
                                                            Ident («namespace».Short (implode (lit "v28")))],
                                                        Ident («namespace».Short (implode (lit "v30")))],
                                                    Lit (IntLit (int_of_num 0))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v6")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con none
                                              [App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    Fun (implode (lit "v4"))
                                                      (Con none
                                                        [App (Test (Compare Lt) IntT)
                                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                          Ident («namespace».Short (implode (lit "v4")))])],
                                                Ident («namespace».Short (implode (lit "v6")))]]]])])]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
                  [Pvar (implode (lit "v23"))],
                Let (some (implode (lit "v21")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v22"))
                            (App (FromTo IntT (WordT W8))
                              [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v22")))]])],
                      App Explode [Ident («namespace».Short (implode (lit "v23")))]])
                  (Let (some (implode (lit "v20")))
                    (App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v21")))])
                    (Let (some (implode (lit "v19")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_make_byte_header"))),
                                  Ident («namespace».Short (implode (lit "v28")))],
                              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                          Ident («namespace».Short (implode (lit "v20")))])
                      (Let (some (implode (lit "v18")))
                        (If
                          (App (Test ast.Equal IntT)
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                      Ident («namespace».Short (implode (lit "v28")))]],
                              Lit (IntLit (int_of_num 32))])
                          (App (Arith ast.Add IntT)
                            [App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 4))],
                              Lit (IntLit (int_of_num 1))])
                          (App (Arith ast.Add IntT)
                            [App (Arith (ast.Div RoundDown) IntT)
                                [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 8))],
                              Lit (IntLit (int_of_num 1))]))
                        (Let (some (implode (lit "v17")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_write_bytes"))),
                                      Ident («namespace».Short (implode (lit "v28")))],
                                  Ident («namespace».Short (implode (lit "v21")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "rich_list_replicate_3"))),
                                      Ident («namespace».Short (implode (lit "v18")))],
                                  Lit (IntLit (int_of_num 0))]])
                          (If
                            (Log Andalso
                              (App (Test (Compare Gt) IntT)
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                      Let (some (implode (lit "k")))
                                        (App (Arith ast.Sub IntT)
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v28")))]],
                                            Lit (IntLit (int_of_num 4))])
                                        (If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Ident («namespace».Short (implode (lit "v18")))])
                              (App (Test (Compare Gt) IntT)
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                          Ident («namespace».Short (implode (lit "v28")))]],
                                  Ident («namespace».Short (implode (lit "v18")))]))
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Con none
                                      [App (Test (Compare Leq) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_make_ptr"))),
                                                        Ident («namespace».Short (implode (lit "v28")))],
                                                    Ident («namespace».Short (implode (lit "v30")))],
                                                Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v18")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [App (Test (Compare Lt) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v19")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "map")))),
                                                Fun (implode (lit "v16"))
                                                  (Con none
                                                    [App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                      Ident («namespace».Short (implode (lit "v16")))])],
                                            Ident («namespace».Short (implode (lit "v17")))]]]])
                            (Con (some («namespace».Short (implode (lit "None")))) []))))))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
                  [Pvar (implode (lit "v27"))],
                Let (some (implode (lit "v26")))
                  (If
                    (App Equality
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                            Ident («namespace».Short (implode (lit "v28")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Arch32")))))
                          []])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App (Arith (ast.Div RoundDown) IntT)
                          [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v27")))],
                            Lit (IntLit (int_of_num 4294967296))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (Arith (ast.Mod RoundDown) IntT)
                              [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v27")))],
                                Lit (IntLit (int_of_num 4294967296))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v27")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]))
                  (Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                Ident («namespace».Short (implode (lit "v28")))],
                            Ident («namespace».Short (implode (lit "data_to_word_word64_tag")))],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v26")))]])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v25"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Con none
                              [Con none
                                  [App (Test (Compare Leq) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_make_ptr"))),
                                                    Ident («namespace».Short (implode (lit "v28")))],
                                                Ident («namespace».Short (implode (lit "v30")))],
                                            Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "length")))),
                                            Ident («namespace».Short (implode (lit "v26")))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v24"))
                                              (Con none
                                                [App (Test (Compare Lt) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                                  Ident («namespace».Short (implode (lit "v24")))])],
                                        Ident («namespace».Short (implode (lit "v26")))]]]])]))]))))

/- HOL4: from_dataProg_env_36 = write «data_to_word_part_to_words» data_to_word_part_to_words_v from_dataProg_env_35 -/
def from_dataProg_env_36 : sem_env v :=
  write (implode (lit "data_to_word_part_to_words")) data_to_word_part_to_words_v from_dataProg_env_35

/- HOL4: data_to_word_parts_to_words_v =
  Recclosure (merge_env from_dataProg_env_36 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_parts_to_words»,«v13»,
      Fun «v10»
        (Fun «v9»
           (Fun «v12»
              (Fun «v11»
                 (Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Con (SOME (Short «Some»))
                        [Con NONE
                           [App Opapp
                              [App Opapp [Var (Short «data_to_word_lookup_mem»); Var (Short «v10»)];
                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]);
                     (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                      Mat
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «data_to_word_part_to_words»); Var (Short «v13»)];
                                  Var (Short «v10»)]; Var (Short «v8»)]; Var (Short «v11»)])
                        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                          Mat (Var (Short «v6»))
                            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                              Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_parts_to_words»); Var (Short «v13»)];
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v9»)];
                                                   Var (Short «v5»)]; Var (Short «v10»)]];
                                          App (Arith Add IntT) [Var (Short «v9»); Lit (IntLit 1)]]; Var (Short «v7»)];
                                    App (Arith Add IntT)
                                      [Var (Short «v11»);
                                       App (Arith Mul IntT)
                                         [App Opapp
                                            [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                             App Opapp
                                               [Var
                                                  (Long «from_labProg»
                                                     (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                Var (Short «v13»)]];
                                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]]])
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                  Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con (SOME (Short «Some»))
                                        [Con NONE
                                           [Var (Short «v2»); App ListAppend [Var (Short «v4»); Var (Short «v1»)]]])])])])])])))))]
    «data_to_word_parts_to_words» -/
def data_to_word_parts_to_words_v : v :=
  Recclosure (merge_env from_dataProg_env_36 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_parts_to_words"), implode (lit "v13"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v12"))
              (Fun (implode (lit "v11"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_lookup_mem"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 1))])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_part_to_words"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v11")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                            Mat (Ident («namespace».Short (implode (lit "v6"))))
                              [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "data_to_word_parts_to_words"))),
                                                        Ident («namespace».Short (implode (lit "v13")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "sptree_insert_1"))),
                                                                Ident («namespace».Short (implode (lit "v9")))],
                                                            Ident («namespace».Short (implode (lit "v5")))],
                                                        Ident («namespace».Short (implode (lit "v10")))]],
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Lit (IntLit (int_of_num 1))]],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v11"))),
                                            App (Arith ast.Mul IntT)
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                        Ident («namespace».Short (implode (lit "v13")))]],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v4")))]]]])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v3"))],
                                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      App ListAppend
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident
                                                            («namespace».Short (implode (lit "v1")))]]])])])])])])))))]
    (implode (lit "data_to_word_parts_to_words"))

/- HOL4: from_dataProg_env_37 = write «data_to_word_parts_to_words» data_to_word_parts_to_words_v from_dataProg_env_36 -/
def from_dataProg_env_37 : sem_env v :=
  write (implode (lit "data_to_word_parts_to_words")) data_to_word_parts_to_words_v from_dataProg_env_36

/- HOL4: data_to_word_const_parts_to_words_v =
  Closure (merge_env from_dataProg_env_37 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [App Opapp
                   [App Opapp [Var (Short «data_to_word_parts_to_words»); Var (Short «v1»)]; Con (SOME (Short «Ln»)) []];
                 Lit (IntLit 0)]; Var (Short «v2»)]; Lit (IntLit 0)])) -/
def data_to_word_const_parts_to_words_v : v :=
  Closure (merge_env from_dataProg_env_37 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_parts_to_words"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []],
                  Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "v2")))],
          Lit (IntLit (int_of_num 0))]))

/- HOL4: from_dataProg_env_38 =
  write «data_to_word_const_parts_to_words» data_to_word_const_parts_to_words_v from_dataProg_env_37 -/
def from_dataProg_env_38 : sem_env v :=
  write (implode (lit "data_to_word_const_parts_to_words")) data_to_word_const_parts_to_words_v from_dataProg_env_37

/- HOL4: data_to_word_storeanyconsts_v =
  Closure (merge_env from_dataProg_env_38 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Fun «v8»
             (Fun «v7»
                (Mat (Var (Short «v7»))
                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                     Let (SOME «v1»)
                       (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                          [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                             [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) [];
                              Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v5»)]];
                           Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Var (Short «v4»);
                              If (Var (Short «v3»))
                                (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                   [Con (SOME (Short «Add»)) [];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Var (Short «v6»)];
                                          Con (SOME (Short «[]»)) []]]])
                                (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)])]])
                       (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v8»)]) (Var (Short «v1»))
                          (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                             [Con (SOME (Long «from_wordProg» (Short «Storeconsts»)))
                                [Var (Short «v5»); Var (Short «v6»); Var (Short «v5»); Var (Short «v6»);
                                 Var (Short «v8»)]; Var (Short «v1»)])))]))))) -/
def data_to_word_storeanyconsts_v : v :=
  Closure (merge_env from_dataProg_env_38 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Let (some (implode (lit "v1")))
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Set_1")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_stackProg"))
                                  («namespace».Short (implode (lit "Nextfree")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Ident («namespace».Short (implode (lit "v5")))]],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            If (Ident («namespace».Short (implode (lit "v3"))))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Ident («namespace».Short (implode (lit "v2")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [Ident («namespace».Short (implode (lit "v6")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Ident («namespace».Short (implode (lit "v2")))])]])
                    (If
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Ident («namespace».Short (implode (lit "v1"))))
                      (Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Seq_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Storeconsts")))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v6"))),
                              Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v6"))),
                              Ident («namespace».Short (implode (lit "v8")))],
                          Ident («namespace».Short (implode (lit "v1")))])))])))))

/- HOL4: from_dataProg_env_39 = write «data_to_word_storeanyconsts» data_to_word_storeanyconsts_v from_dataProg_env_38 -/
def from_dataProg_env_39 : sem_env v :=
  write (implode (lit "data_to_word_storeanyconsts")) data_to_word_storeanyconsts_v from_dataProg_env_38

/- HOL4: data_to_word_setbool_v =
  Closure (merge_env from_dataProg_env_39 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Long «from_wordProg» (Short «If»)))
                [Var (Short «v1»); Var (Short «v3»); Var (Short «v4»);
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Var (Short «v2»); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Var (Short «v2»); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]])))) -/
def data_to_word_setbool_v : v :=
  Closure (merge_env from_dataProg_env_39 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3"))),
              Ident («namespace».Short (implode (lit "v4"))),
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 2))]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]]]))))

/- HOL4: from_dataProg_env_40 = write «data_to_word_setbool» data_to_word_setbool_v from_dataProg_env_39 -/
def from_dataProg_env_40 : sem_env v :=
  write (implode (lit "data_to_word_setbool")) data_to_word_setbool_v from_dataProg_env_39

/- HOL4: data_to_word_assigncmp_v =
  Closure (merge_env from_dataProg_env_40 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Mat (Var (Short «v2»))
                [(Pcon (SOME (Long «Ast» (Short «Lt»))) [],
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «data_to_word_setbool»); Var (Short «v1»)];
                           Con (SOME (Short «Lower»)) []]; Var (Short «v3»)];
                     Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Gt»))) [],
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «data_to_word_setbool»); Var (Short «v1»)];
                           Con (SOME (Short «Lower»)) []]; Var (Short «v4»)];
                     Con (SOME (Short «Reg_1»)) [Var (Short «v3»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Leq»))) [],
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «data_to_word_setbool»); Var (Short «v1»)];
                           Con (SOME (Short «Notlower»)) []]; Var (Short «v4»)];
                     Con (SOME (Short «Reg_1»)) [Var (Short «v3»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Geq»))) [],
                  App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «data_to_word_setbool»); Var (Short «v1»)];
                           Con (SOME (Short «Notlower»)) []]; Var (Short «v3»)];
                     Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]])])))) -/
def data_to_word_assigncmp_v : v :=
  Closure (merge_env from_dataProg_env_40 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v2"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt"))))) [],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_setbool"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "Lower")))) []],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Gt"))))) [],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_setbool"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "Lower")))) []],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq"))))) [],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_setbool"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "Notlower")))) []],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [Ident («namespace».Short (implode (lit "v3")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq"))))) [],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_setbool"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "Notlower")))) []],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [Ident («namespace».Short (implode (lit "v4")))]])]))))

/- HOL4: from_dataProg_env_41 = write «data_to_word_assigncmp» data_to_word_assigncmp_v from_dataProg_env_40 -/
def from_dataProg_env_41 : sem_env v :=
  write (implode (lit "data_to_word_assigncmp")) data_to_word_assigncmp_v from_dataProg_env_40

/- HOL4: data_to_word_arg1_v =
  Closure (merge_env from_dataProg_env_41 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v5»
       (Fun «v7»
          (Mat (Var (Short «v6»))
             [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
              (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
               Mat (Var (Short «v3»))
                 [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «v5»); Var (Short «v4»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v7»))])]))) -/
def data_to_word_arg1_v : v :=
  Closure (merge_env from_dataProg_env_41 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v7"))
        (Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v7")))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Ident («namespace».Short (implode (lit "v7"))))])])))

/- HOL4: from_dataProg_env_42 = write «data_to_word_arg1» data_to_word_arg1_v from_dataProg_env_41 -/
def from_dataProg_env_42 : sem_env v :=
  write (implode (lit "data_to_word_arg1")) data_to_word_arg1_v from_dataProg_env_41

/- HOL4: data_to_word_arg2_v =
  Closure (merge_env from_dataProg_env_42 (merge_env from_wordProg_env_403 init_env)) «v14»
    (Fun «v13»
       (Fun «v15»
          (Mat (Var (Short «v14»))
             [(Pcon (SOME (Short «::»)) [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]],
               App Opapp [App Opapp [Var (Short «v13»); Var (Short «v8»)]; Var (Short «v7»)]);
              (Pvar «v12»,Var (Short «v15»))]))) -/
def data_to_word_arg2_v : v :=
  Closure (merge_env from_dataProg_env_42 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Fun (implode (lit "v15"))
        (Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v8")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pcon (some («namespace».Short (implode (lit "[]")))) []]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v8")))],
                  Ident («namespace».Short (implode (lit "v7")))]),
            (Pvar (implode (lit "v12")), Ident («namespace».Short (implode (lit "v15"))))])))

/- HOL4: from_dataProg_env_43 = write «data_to_word_arg2» data_to_word_arg2_v from_dataProg_env_42 -/
def from_dataProg_env_43 : sem_env v :=
  write (implode (lit "data_to_word_arg2")) data_to_word_arg2_v from_dataProg_env_42

/- HOL4: data_to_word_arg3_v =
  Closure (merge_env from_dataProg_env_43 (merge_env from_wordProg_env_403 init_env)) «v20»
    (Fun «v19»
       (Fun «v21»
          (Mat (Var (Short «v20»))
             [(Pcon (SOME (Short «::»))
                 [Pvar «v14»;
                  Pcon (SOME (Short «::»))
                    [Pvar «v12»; Pcon (SOME (Short «::»)) [Pvar «v11»; Pcon (SOME (Short «[]»)) []]]],
               App Opapp
                 [App Opapp [App Opapp [Var (Short «v19»); Var (Short «v14»)]; Var (Short «v12»)]; Var (Short «v11»)]);
              (Pvar «v18»,Var (Short «v21»))]))) -/
def data_to_word_arg3_v : v :=
  Closure (merge_env from_dataProg_env_43 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v19"))
      (Fun (implode (lit "v21"))
        (Mat (Ident («namespace».Short (implode (lit "v20"))))
          [(Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v14")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v12")),
                      Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v11")), Pcon (some («namespace».Short (implode (lit "[]")))) []]]],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "v19"))),
                          Ident («namespace».Short (implode (lit "v14")))],
                      Ident («namespace».Short (implode (lit "v12")))],
                  Ident («namespace».Short (implode (lit "v11")))]),
            (Pvar (implode (lit "v18")), Ident («namespace».Short (implode (lit "v21"))))])))

/- HOL4: from_dataProg_env_44 = write «data_to_word_arg3» data_to_word_arg3_v from_dataProg_env_43 -/
def from_dataProg_env_44 : sem_env v :=
  write (implode (lit "data_to_word_arg3")) data_to_word_arg3_v from_dataProg_env_43

/- HOL4: data_to_word_arg4_v =
  Closure (merge_env from_dataProg_env_44 (merge_env from_wordProg_env_403 init_env)) «v26»
    (Fun «v25»
       (Fun «v27»
          (Mat (Var (Short «v26»))
             [(Pcon (SOME (Short «::»))
                 [Pvar «v20»;
                  Pcon (SOME (Short «::»))
                    [Pvar «v18»;
                     Pcon (SOME (Short «::»))
                       [Pvar «v16»; Pcon (SOME (Short «::»)) [Pvar «v15»; Pcon (SOME (Short «[]»)) []]]]],
               App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «v25»); Var (Short «v20»)]; Var (Short «v18»)]; Var (Short «v16»)];
                  Var (Short «v15»)]); (Pvar «v24»,Var (Short «v27»))]))) -/
def data_to_word_arg4_v : v :=
  Closure (merge_env from_dataProg_env_44 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v26"))
    (Fun (implode (lit "v25"))
      (Fun (implode (lit "v27"))
        (Mat (Ident («namespace».Short (implode (lit "v26"))))
          [(Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v20")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v18")),
                      Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v16")),
                          Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v15")), Pcon (some («namespace».Short (implode (lit "[]")))) []]]]],
              App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v25"))),
                              Ident («namespace».Short (implode (lit "v20")))],
                          Ident («namespace».Short (implode (lit "v18")))],
                      Ident («namespace».Short (implode (lit "v16")))],
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pvar (implode (lit "v24")), Ident («namespace».Short (implode (lit "v27"))))])))

/- HOL4: from_dataProg_env_45 = write «data_to_word_arg4» data_to_word_arg4_v from_dataProg_env_44 -/
def from_dataProg_env_45 : sem_env v :=
  write (implode (lit "data_to_word_arg4")) data_to_word_arg4_v from_dataProg_env_44

/- HOL4: data_to_word_smallnumcompare_v =
  Closure (merge_env from_dataProg_env_45 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Long «from_wordProg» (Short «If»)))
                [Var (Short «v1»); App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                 Con (SOME (Short «Reg_1»)) [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                    Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                    Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]])))) -/
def data_to_word_smallnumcompare_v : v :=
  Closure (merge_env from_dataProg_env_45 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
            [Ident («namespace».Short (implode (lit "v1"))),
              App Opapp
                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                  Ident («namespace».Short (implode (lit "v3")))],
              Con (some («namespace».Short (implode (lit "Reg_1"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 2))]],
              Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]]]))))

/- HOL4: from_dataProg_env_46 = write «data_to_word_smallnumcompare» data_to_word_smallnumcompare_v from_dataProg_env_45 -/
def from_dataProg_env_46 : sem_env v :=
  write (implode (lit "data_to_word_smallnumcompare")) data_to_word_smallnumcompare_v from_dataProg_env_45

/- HOL4: data_to_word_smallnummul_v =
  Closure (merge_env from_dataProg_env_46 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 1);
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «data_to_word_shiftvar»);
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []];
                             App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]]; Lit (IntLit 1)]];
                    Con (SOME (Short «::»))
                      [If
                         (App Opapp
                            [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_imul»));
                             Var (Short «v1»)])
                         (Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Imul»))
                                  [Lit (IntLit 1); Lit (IntLit 1);
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]; Lit (IntLit 3)]]])
                         (Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Longmul»))
                                  [Lit (IntLit 3); Lit (IntLit 1); Lit (IntLit 1);
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]]]]);
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                             Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def data_to_word_smallnummul_v : v :=
  Closure (merge_env from_dataProg_env_46 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Lit (IntLit (int_of_num 1)),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Asr")))))
                                    []],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Lit (IntLit (int_of_num 1))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [If
                        (App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_imul")))),
                            Ident («namespace».Short (implode (lit "v1")))])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Inst_1")))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Imul"))))
                                  [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1)),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (IntLit (int_of_num 3))]]])
                        (Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Inst_1")))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Longmul"))))
                                  [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1)),
                                    Lit (IntLit (int_of_num 1)),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]]]),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: from_dataProg_env_47 = write «data_to_word_smallnummul» data_to_word_smallnummul_v from_dataProg_env_46 -/
def from_dataProg_env_47 : sem_env v :=
  write (implode (lit "data_to_word_smallnummul")) data_to_word_smallnummul_v from_dataProg_env_46

/- HOL4: data_to_word_smallnumdivloop_v =
  Recclosure (merge_env from_dataProg_env_47 (merge_env from_wordProg_env_403 init_env))
    [(«data_to_word_smallnumdivloop»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [])
           (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
              [App Opapp
                 [Var (Short «data_to_word_list_seq»);
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                       [Lit (IntLit 3);
                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                          [Con (SOME (Short «Add»)) [];
                           Con (SOME (Short «::»))
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Var (Short «v1»)];
                                       Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 3)]; Lit (IntLit 1)];
                              Con (SOME (Short «::»))
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «data_to_word_shiftvar»); Var (Short «v1»)];
                                          Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 5)];
                                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                          [Lit (IntLit 5);
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «data_to_word_shiftvar»); Var (Short «v1»)];
                                    Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 5)]; Lit (IntLit 1)]];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [Lit (IntLit 1);
                              App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «data_to_word_shiftvar»); Var (Short «v1»)];
                                       Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 1)]; Lit (IntLit 1)]];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «from_wordProg» (Short «If»)))
                                [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)];
                                 Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                 App Opapp
                                   [Var (Short «data_to_word_list_seq»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                         [Lit (IntLit 3);
                                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                                            [Con (SOME (Short «Sub»)) [];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 7)];
                                                   Con (SOME (Short «[]»)) []]]]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [Lit (IntLit 1);
                                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                                               [Con (SOME (Short «Add»)) [];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                          Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]];
               App Opapp
                 [App Opapp [Var (Short «data_to_word_smallnumdivloop»); Var (Short «v1»)];
                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))]])))] «data_to_word_smallnumdivloop» -/
def data_to_word_smallnumdivloop_v : v :=
  Recclosure (merge_env from_dataProg_env_47 (merge_env from_wordProg_env_403 init_env))
    [(implode (lit "data_to_word_smallnumdivloop"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1")))))
              [])
            (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 3)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 3))],
                                        Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 5))],
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 5)),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lsl")))))
                                              []],
                                        Lit (IntLit (int_of_num 5))],
                                    Lit (IntLit (int_of_num 1))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 1)),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Lsl")))))
                                                  []],
                                            Lit (IntLit (int_of_num 1))],
                                        Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                          [Lit (IntLit (int_of_num 7))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Skip_1")))))
                                          [],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [Lit (IntLit (int_of_num 3)),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Op")))))
                                                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Var_1")))))
                                                              [Lit (IntLit (int_of_num 3))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Var_1")))))
                                                                  [Lit (IntLit (int_of_num 7))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [Lit (IntLit (int_of_num 1)),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Var_1")))))
                                                                  [Lit (IntLit (int_of_num 1))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [Lit (IntLit (int_of_num 1))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_smallnumdivloop"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])))]
    (implode (lit "data_to_word_smallnumdivloop"))

/- HOL4: from_dataProg_env_48 = write «data_to_word_smallnumdivloop» data_to_word_smallnumdivloop_v from_dataProg_env_47 -/
def from_dataProg_env_48 : sem_env v :=
  write (implode (lit "data_to_word_smallnumdivloop")) data_to_word_smallnumdivloop_v from_dataProg_env_47

/- HOL4: data_to_word_smallnumunsigneddiv_v =
  Closure (merge_env from_dataProg_env_48 (merge_env from_wordProg_env_403 init_env)) «v1»
    (If (App Opapp [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_div»)); Var (Short «v1»)])
       (App Opapp
          [Var (Short «data_to_word_list_seq»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                [Con (SOME (Short «Arith»))
                   [Con (SOME (Short «Div_1»)) [Lit (IntLit 1); Lit (IntLit 5); Lit (IntLit 7)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                   [Con (SOME (Short «Arith»))
                      [Con (SOME (Short «Longmul»)) [Lit (IntLit 9); Lit (IntLit 3); Lit (IntLit 1); Lit (IntLit 7)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 3);
                       Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Sub»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]])
       (If
          (App Opapp
             [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_longdiv»)); Var (Short «v1»)])
          (App Opapp
             [Var (Short «data_to_word_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 3); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Longdiv»))
                            [Lit (IntLit 1); Lit (IntLit 3); Lit (IntLit 3); Lit (IntLit 5); Lit (IntLit 7)]]];
                    Con (SOME (Short «[]»)) []]]])
          (App Opapp
             [Var (Short «data_to_word_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 1); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 3); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp
                            [Var (Short «data_to_word_smallnumdivloop»);
                             App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]];
                          App Opapp
                            [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                             App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]]]]))) -/
def data_to_word_smallnumunsigneddiv_v : v :=
  Closure (merge_env from_dataProg_env_48 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (If
      (App Opapp
        [Ident
            («namespace».Long (implode (lit "from_labProg"))
              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_div")))),
          Ident («namespace».Short (implode (lit "v1")))])
      (App Opapp
        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Inst_1")))))
                [Con (some («namespace».Short (implode (lit "Arith"))))
                    [Con (some («namespace».Short (implode (lit "Div_1"))))
                        [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 7))]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Inst_1")))))
                    [Con (some («namespace».Short (implode (lit "Arith"))))
                        [Con (some («namespace».Short (implode (lit "Longmul"))))
                            [Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1)),
                              Lit (IntLit (int_of_num 7))]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 3)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [Lit (IntLit (int_of_num 5))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Lit (IntLit (int_of_num 3))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
      (If
        (App Opapp
          [Ident
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_longdiv")))),
            Ident («namespace».Short (implode (lit "v1")))])
        (App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 3)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Inst_1")))))
                      [Con (some («namespace».Short (implode (lit "Arith"))))
                          [Con (some («namespace».Short (implode (lit "Longdiv"))))
                              [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 3)),
                                Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 7))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
        (App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 1)),
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Const_2")))))
                      [Lit (IntLit (int_of_num 0))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 3)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 0))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_smallnumdivloop"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                        Ident («namespace».Short (implode (lit "v1")))]]],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                    Ident («namespace».Short (implode (lit "v1")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_dataProg_env_49 =
  write «data_to_word_smallnumunsigneddiv» data_to_word_smallnumunsigneddiv_v from_dataProg_env_48 -/
def from_dataProg_env_49 : sem_env v :=
  write (implode (lit "data_to_word_smallnumunsigneddiv")) data_to_word_smallnumunsigneddiv_v from_dataProg_env_48

/- HOL4: data_to_word_smallnumdivmod_v =
  Closure (merge_env from_dataProg_env_49 (merge_env from_wordProg_env_403 init_env)) «v1»
    (App Opapp
       [Var (Short «data_to_word_list_seq»);
        Con (SOME (Short «::»))
          [Con (SOME (Long «from_wordProg» (Short «If»)))
             [Con (SOME (Short «Less_1»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
              Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 5);
                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «Sub»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «data_to_word_shiftvar»);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []];
                                Lit (IntLit 2)]; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
              Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [Lit (IntLit 5);
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «data_to_word_shiftvar»);
                             App Opapp
                               [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                App Opapp
                                  [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                   Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []]; Lit (IntLit 2)];
                    Lit (IntLit 1)]]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «from_wordProg» (Short «If»)))
                [Con (SOME (Short «Less_1»)) []; Lit (IntLit 4); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 7);
                    Con (SOME (Long «from_wordProg» (Short «Op»)))
                      [Con (SOME (Short «Sub»)) [];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «data_to_word_shiftvar»);
                                         App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []];
                                   Lit (IntLit 4)]; Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [Lit (IntLit 7);
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [Var (Short «data_to_word_shiftvar»);
                                App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []]; Lit (IntLit 4)];
                       Lit (IntLit 1)]]];
              Con (SOME (Short «::»))
                [App Opapp [Var (Short «data_to_word_smallnumunsigneddiv»); Var (Short «v1»)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Lit (IntLit 3);
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «data_to_word_shiftvar»);
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 3)];
                          Lit (IntLit 1)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «If»)))
                         [Con (SOME (Short «Less_1»)) []; Lit (IntLit 2); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 3);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Sub»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                      Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 5);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Xor»)) [];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 2)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                      Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «If»)))
                               [Con (SOME (Short «Less_1»)) []; Lit (IntLit 5);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Con (SOME (Long «from_wordProg» (Short «Op»)))
                                     [Con (SOME (Short «Sub»)) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                  [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 3);
                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                   Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                   App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 5);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Xor»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 4)];
                                                     Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Less_1»)) []; Lit (IntLit 5);
                                               Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                               App Opapp
                                                 [Var (Short «data_to_word_list_seq»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                          [Con (SOME (Short «Sub»)) [];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                [Lit (IntLit 1)];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                   [Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [Lit (IntLit 3);
                                                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                             [Con (SOME (Short «Add»)) [];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                   [Lit (IntLit 3)];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [Lit (IntLit 4)]; Con (SOME (Short «[]»)) []]]]];
                                                        Con (SOME (Short «[]»)) []]]];
                                               Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []];
                                            Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «data_to_word_shiftvar»);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                            Lit (IntLit 1)]; Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]]]]]]]]) -/
def data_to_word_smallnumdivmod_v : v :=
  Closure (merge_env from_dataProg_env_49 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
        Con (some («namespace».Short (implode (lit "::"))))
          [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
              [Con (some («namespace».Short (implode (lit "Less_1")))) [], Lit (IntLit (int_of_num 2)),
                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 5)),
                    Con
                      (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Asr")))))
                                              []],
                                        Lit (IntLit (int_of_num 2))],
                                    Lit (IntLit (int_of_num 1))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [Lit (IntLit (int_of_num 5)),
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                            Ident («namespace».Short (implode (lit "v1")))]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                                  []],
                            Lit (IntLit (int_of_num 2))],
                        Lit (IntLit (int_of_num 1))]]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                  [Con (some («namespace».Short (implode (lit "Less_1")))) [], Lit (IntLit (int_of_num 4)),
                    Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 7)),
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Sub")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Const_2")))))
                                  [Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v1")))]]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Asr")))))
                                                  []],
                                            Lit (IntLit (int_of_num 4))],
                                        Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [Lit (IntLit (int_of_num 7)),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                Ident («namespace».Short (implode (lit "v1")))]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Asr")))))
                                      []],
                                Lit (IntLit (int_of_num 4))],
                            Lit (IntLit (int_of_num 1))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_smallnumunsigneddiv"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 3)),
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lsl")))))
                                          []],
                                    Lit (IntLit (int_of_num 3))],
                                Lit (IntLit (int_of_num 1))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Less_1")))) [], Lit (IntLit (int_of_num 2)),
                                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 3)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 3))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 5)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 4))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                        Lit (IntLit (int_of_num 5)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 0))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [Lit (IntLit (int_of_num 1)),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Op")))))
                                              [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Var_1")))))
                                                          [Lit (IntLit (int_of_num 1))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Skip_1")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                            Lit (IntLit (int_of_num 3)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 0))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [Lit (IntLit (int_of_num 5)),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con (some («namespace».Short (implode (lit "Xor")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Var_1")))))
                                                                  [Lit (IntLit (int_of_num 3))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Var_1")))))
                                                                      [Lit (IntLit (int_of_num 4))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "If")))))
                                                          [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                                            Lit (IntLit (int_of_num 5)),
                                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                              [Lit (IntLit (int_of_num 0))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_list_seq"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Assign")))))
                                                                      [Lit (IntLit (int_of_num 1)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short (implode (lit "Op")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Sub"))))
                                                                              [],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Var_1")))))
                                                                                  [Lit (IntLit (int_of_num 1))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "from_wordProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Const_2")))))
                                                                                      [Lit (IntLit (int_of_num 1))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Assign")))))
                                                                          [Lit (IntLit (int_of_num 3)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Op")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Add"))))
                                                                                  [],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode
                                                                                            (lit "from_wordProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Var_1")))))
                                                                                      [Lit (IntLit (int_of_num 3))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_wordProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Var_1")))))
                                                                                          [Lit (IntLit (int_of_num 4))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Skip_1")))))
                                                              []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [Lit (IntLit (int_of_num 1)),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_shiftvar"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "asm_arch_width_bits")))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v1")))]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lsl")))))
                                                              []],
                                                        Lit (IntLit (int_of_num 1))],
                                                    Lit (IntLit (int_of_num 1))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]])

/- HOL4: from_dataProg_env_50 = write «data_to_word_smallnumdivmod» data_to_word_smallnumdivmod_v from_dataProg_env_49 -/
def from_dataProg_env_50 : sem_env v :=
  write (implode (lit "data_to_word_smallnumdivmod")) data_to_word_smallnumdivmod_v from_dataProg_env_49

/- HOL4: data_to_word_adjust_sets_v =
  Closure (merge_env from_dataProg_env_50 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Con NONE
       [Con (SOME (Short «Ls»)) [Con NONE []]; App Opapp [Var (Short «data_to_word_adjust_set»); Var (Short «v1»)]]) -/
def data_to_word_adjust_sets_v : v :=
  Closure (merge_env from_dataProg_env_50 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Con none
      [Con (some («namespace».Short (implode (lit "Ls")))) [Con none []],
        App Opapp
          [Ident («namespace».Short (implode (lit "data_to_word_adjust_set"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_dataProg_env_51 = write «data_to_word_adjust_sets» data_to_word_adjust_sets_v from_dataProg_env_50 -/
def from_dataProg_env_51 : sem_env v :=
  write (implode (lit "data_to_word_adjust_sets")) data_to_word_adjust_sets_v from_dataProg_env_50

/- HOL4: data_to_word_get_names_v =
  Closure (merge_env from_dataProg_env_51 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def data_to_word_get_names_v : v :=
  Closure (merge_env from_dataProg_env_51 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_dataProg_env_52 = write «data_to_word_get_names» data_to_word_get_names_v from_dataProg_env_51 -/
def from_dataProg_env_52 : sem_env v :=
  write (implode (lit "data_to_word_get_names")) data_to_word_get_names_v from_dataProg_env_51

/- HOL4: data_to_word_smallnumdivcall_v =
  Closure (merge_env from_dataProg_env_52 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v5»
       (Fun «v3»
          (Fun «v1»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                               [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                  [Con (SOME (Short «Some»))
                                     [Con NONE
                                        [Con (SOME (Short «::»))
                                           [Lit (IntLit 1);
                                            Con (SOME (Short «::»)) [Lit (IntLit 3); Con (SOME (Short «[]»)) []]];
                                         Con NONE
                                           [App Opapp
                                              [Var (Short «data_to_word_adjust_sets»);
                                               App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v4»)]];
                                            Con NONE
                                              [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                               Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                   Con (SOME (Short «Some»)) [Lit (IntLit 37)];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                         Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                  [Lit (IntLit 2);
                                   Con (SOME (Short «::»))
                                     [Con NONE
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                                         If (Var (Short «v2»)) (Lit (IntLit 3)) (Lit (IntLit 1))];
                                      Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]))))))) -/
def data_to_word_smallnumdivcall_v : v :=
  Closure (merge_env from_dataProg_env_52 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v1"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v7"))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Mustterminate")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Call_1")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (IntLit (int_of_num 1)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (IntLit (int_of_num 3)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                                    Ident («namespace».Short (implode (lit "v4")))]],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Skip_1")))))
                                                  [],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    Ident («namespace».Short (implode (lit "v3")))]]]]],
                                Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 37))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "None")))) []]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Move")))))
                              [Lit (IntLit (int_of_num 2)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        If (Ident («namespace».Short (implode (lit "v2"))))
                                          (Lit (IntLit (int_of_num 3))) (Lit (IntLit (int_of_num 1)))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])))))))

/- HOL4: from_dataProg_env_53 = write «data_to_word_smallnumdivcall» data_to_word_smallnumdivcall_v from_dataProg_env_52 -/
def from_dataProg_env_53 : sem_env v :=
  write (implode (lit "data_to_word_smallnumdivcall")) data_to_word_smallnumdivcall_v from_dataProg_env_52

/- HOL4: data_to_word_smallnumdiv_v =
  Closure (merge_env from_dataProg_env_53 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v6»
          (Fun «v4»
             (Fun «v2»
                (Fun «v5»
                   (Fun «v7»
                      (Fun «v8»
                         (If
                            (App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_idiv»));
                                Var (Short «v1»)])
                            (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_smalldivmod»); Var (Short «v3»)];
                                      Var (Short «v7»)]; Var (Short «v8»)];
                                Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                   If (Var (Short «v3»))
                                     (Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)])
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «data_to_word_shiftvar»);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                            Lit (IntLit 1)]; Lit (IntLit 1)])]])
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_smallnumdivcall»); Var (Short «v3»)];
                                               Var (Short «v6»)]; Var (Short «v4»)]; Var (Short «v2»)];
                                      Var (Short «v5»)]; Var (Short «v7»)]; Var (Short «v8»)]))))))))) -/
def data_to_word_smallnumdiv_v : v :=
  Closure (merge_env from_dataProg_env_53 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v5"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
                  (If
                    (App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_idiv")))),
                        Ident («namespace».Short (implode (lit "v1")))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_smalldivmod"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v8")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            If (Ident («namespace».Short (implode (lit "v3"))))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Lit (IntLit (int_of_num 3))])
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                      Ident («namespace».Short (implode (lit "v1")))]]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsl")))))
                                            []],
                                      Lit (IntLit (int_of_num 1))],
                                  Lit (IntLit (int_of_num 1))])]])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_smallnumdivcall"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v8")))])))))))))

/- HOL4: from_dataProg_env_54 = write «data_to_word_smallnumdiv» data_to_word_smallnumdiv_v from_dataProg_env_53 -/
def from_dataProg_env_54 : sem_env v :=
  write (implode (lit "data_to_word_smallnumdiv")) data_to_word_smallnumdiv_v from_dataProg_env_53

/- HOL4: data_to_word_assign_const_v =
  Closure (merge_env from_dataProg_env_54 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v3»
       (Fun «v1»
          (Con NONE
             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                 Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                   [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]]]; Var (Short «v3»)]))) -/
def data_to_word_assign_const_v : v :=
  Closure (merge_env from_dataProg_env_54 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (Con none
          [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Con
                  (some
                    («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
                  [App (Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v2")))]]],
            Ident («namespace».Short (implode (lit "v3")))])))

/- HOL4: from_dataProg_env_55 = write «data_to_word_assign_const» data_to_word_assign_const_v from_dataProg_env_54 -/
def from_dataProg_env_55 : sem_env v :=
  write (implode (lit "data_to_word_assign_const")) data_to_word_assign_const_v from_dataProg_env_54

/- HOL4: WORDLANG_EXP_TYPE Unit data_to_word_unit_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_dataProg_env_55 (merge_env from_wordProg_env_403 init_env))
      (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]) (build_state (refs ++ refs') po')
      data_to_word_unit_v ∧
    (no_change_refs (Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def data_to_word_unit_v : v := (HOL.Aux.specPick fun x => WORDLANG_EXP_TYPE data_to_word.Unit x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_dataProg_env_55 (merge_env from_wordProg_env_403 init_env))
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
            [Lit (IntLit (int_of_num 0))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Const_2")))))
              [Lit (IntLit (int_of_num 0))]) →
          refs' = [])).val

/- HOL4: from_dataProg_env_56 = write «data_to_word_unit» data_to_word_unit_v from_dataProg_env_55 -/
def from_dataProg_env_56 : sem_env v :=
  write (implode (lit "data_to_word_unit")) data_to_word_unit_v from_dataProg_env_55

/- HOL4: data_to_word_assign_setglobalsptr_v =
  Closure (merge_env from_dataProg_env_56 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Con NONE
                [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                   [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                      [Con (SOME (Long «from_stackProg» (Short «Globals»))) [];
                       Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]]];
                    Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                      [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                         [Con (SOME (Long «from_stackProg» (Short «Globreal»))) [];
                          App Opapp
                            [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                             App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]]];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                          Var (Short «data_to_word_unit»)]]]; Var (Short «v3»)])))) -/
def data_to_word_assign_setglobalsptr_v : v :=
  Closure (merge_env from_dataProg_env_56 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Con none
            [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Set_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg"))
                            («namespace».Short (implode (lit "Globals")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Var_1")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v4")))]]],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Set_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_stackProg"))
                                («namespace».Short (implode (lit "Globreal")))))
                            [],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v4")))]]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "data_to_word_unit")))]]],
              Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_dataProg_env_57 =
  write «data_to_word_assign_setglobalsptr» data_to_word_assign_setglobalsptr_v from_dataProg_env_56 -/
def from_dataProg_env_57 : sem_env v :=
  write (implode (lit "data_to_word_assign_setglobalsptr")) data_to_word_assign_setglobalsptr_v from_dataProg_env_56

/- HOL4: data_to_word_assign_global_v =
  Closure (merge_env from_dataProg_env_57 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v4»
       (Fun «v3»
          (Fun «v2»
             (Con NONE
                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                    Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                      [Con (SOME (Long «from_wordProg» (Short «Op»)))
                         [Con (SOME (Short «Add»)) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                               [Con (SOME (Long «from_stackProg» (Short «Globreal»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                  [App (Arith Mul IntT)
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]; App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]]];
                                Con (SOME (Short «[]»)) []]]]]]; Var (Short «v3»)])))) -/
def data_to_word_assign_global_v : v :=
  Closure (merge_env from_dataProg_env_57 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Con none
            [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Load_1")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Lookup")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Globreal")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [App (Arith ast.Mul IntT)
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Lit (IntLit (int_of_num 1))]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
              Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_dataProg_env_58 = write «data_to_word_assign_global» data_to_word_assign_global_v from_dataProg_env_57 -/
def from_dataProg_env_58 : sem_env v :=
  write (implode (lit "data_to_word_assign_global")) data_to_word_assign_global_v from_dataProg_env_57

/- HOL4: data_to_word_assign_setglobal_v =
  Closure (merge_env from_dataProg_env_58 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v4»
       (Fun «v3»
          (Fun «v2»
             (Fun «v5»
                (Con NONE
                   [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                      [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Globreal»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App (Arith Mul IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]];
                                         App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]]];
                                   Con (SOME (Short «[]»)) []]]];
                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                          Var (Short «data_to_word_unit»)]]; Var (Short «v3»)]))))) -/
def data_to_word_assign_setglobal_v : v :=
  Closure (merge_env from_dataProg_env_58 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v5"))
            (Con none
              [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg"))
                          («namespace».Short (implode (lit "Store_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Lookup")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_stackProg"))
                                          («namespace».Short (implode (lit "Globreal")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [App (Arith ast.Mul IntT)
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v1")))]],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Lit (IntLit (int_of_num 1))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v5")))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "data_to_word_unit")))]],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_dataProg_env_59 =
  write «data_to_word_assign_setglobal» data_to_word_assign_setglobal_v from_dataProg_env_58 -/
def from_dataProg_env_59 : sem_env v :=
  write (implode (lit "data_to_word_assign_setglobal")) data_to_word_assign_setglobal_v from_dataProg_env_58

/- HOL4: data_to_word_assign_el_v =
  Closure (merge_env from_dataProg_env_59 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Con NONE
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                       Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_real_offset»); Var (Short «v1»)];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                   Con (SOME (Short «[]»)) []]]]]]; Var (Short «v3»)]))))) -/
def data_to_word_assign_el_v : v :=
  Closure (merge_env from_dataProg_env_59 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con none
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Load_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_real_offset"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v5")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_dataProg_env_60 = write «data_to_word_assign_el» data_to_word_assign_el_v from_dataProg_env_59 -/
def from_dataProg_env_60 : sem_env v :=
  write (implode (lit "data_to_word_assign_el")) data_to_word_assign_el_v from_dataProg_env_59

/- HOL4: data_to_word_assign_elemat_v =
  Closure (merge_env from_dataProg_env_60 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v4»
       (Fun «v3»
          (Fun «v2»
             (Fun «v5»
                (Con NONE
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                       Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                         [Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Add»)) [];
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                     [App (Arith Mul IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]];
                                         App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]]];
                                   Con (SOME (Short «[]»)) []]]]]]; Var (Short «v3»)]))))) -/
def data_to_word_assign_elemat_v : v :=
  Closure (merge_env from_dataProg_env_60 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v5"))
            (Con none
              [Con
                  (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Load_1")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                          [Con (some («namespace».Short (implode (lit "Add")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [App (Arith ast.Mul IntT)
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v1")))]],
                                            App (Arith ast.Add IntT)
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Lit (IntLit (int_of_num 1))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_dataProg_env_61 = write «data_to_word_assign_elemat» data_to_word_assign_elemat_v from_dataProg_env_60 -/
def from_dataProg_env_61 : sem_env v :=
  write (implode (lit "data_to_word_assign_elemat")) data_to_word_assign_elemat_v from_dataProg_env_60

/- HOL4: data_to_word_assign_derefbyte_v =
  Closure (merge_env from_dataProg_env_61 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Con NONE
                   [App Opapp
                      [Var (Short «data_to_word_list_seq»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 1);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_byte_offset»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                      Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Load8»)) []; Lit (IntLit 3);
                                   Con (SOME (Short «Addr»))
                                     [Lit (IntLit 1);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                   Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                     [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                Con (SOME (Short «[]»)) []]]]]; Var (Short «v3»)]))))) -/
def data_to_word_assign_derefbyte_v : v :=
  Closure (merge_env from_dataProg_env_61 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con none
              [App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 1)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v4")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "data_to_word_real_byte_offset"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                  [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                    Lit (IntLit (int_of_num 3)),
                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                      [Lit (IntLit (int_of_num 1)),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_bytes")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                Ident («namespace».Short (implode (lit "v1")))]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lsl")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Lit (IntLit (int_of_num 3))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 1))]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_dataProg_env_62 =
  write «data_to_word_assign_derefbyte» data_to_word_assign_derefbyte_v from_dataProg_env_61 -/
def from_dataProg_env_62 : sem_env v :=
  write (implode (lit "data_to_word_assign_derefbyte")) data_to_word_assign_derefbyte_v from_dataProg_env_61

/- HOL4: data_to_word_assign_derefbit_v =
  Closure (merge_env from_dataProg_env_62 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Con NONE
                   [App Opapp
                      [Var (Short «data_to_word_list_seq»);
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 1);
                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_bit_offset»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                      Con (SOME (Short «[]»)) []]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Load8»)) []; Lit (IntLit 3);
                                   Con (SOME (Short «Addr»))
                                     [Lit (IntLit 1);
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v1»)]]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                   Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                     [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «And»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                 [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                  Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                    [Con (SOME (Short «And»)) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                          [Lit (IntLit 7)];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                             [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                              Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_adjust_var»);
                                                                    Var (Short «v5»)]];
                                                              Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                [Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]]];
                                               Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                Con (SOME (Short «[]»)) []]]]]; Var (Short «v3»)]))))) -/
def data_to_word_assign_derefbit_v : v :=
  Closure (merge_env from_dataProg_env_62 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con none
              [App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Lit (IntLit (int_of_num 1)),
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v4")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_real_bit_offset"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                  [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                    Lit (IntLit (int_of_num 3)),
                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                      [Lit (IntLit (int_of_num 1)),
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_bytes")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                Ident («namespace».Short (implode (lit "v1")))]]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lsl")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Con (some («namespace».Short (implode (lit "And")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Shift_2")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lsr")))))
                                                          [],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Var_1")))))
                                                          [Lit (IntLit (int_of_num 3))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con (some («namespace».Short (implode (lit "And")))) [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 7))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Shift_2")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lsr")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Var_1")))))
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "data_to_word_adjust_var"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Const_2")))))
                                                                          [Lit (IntLit (int_of_num 1))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 1))]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_dataProg_env_63 = write «data_to_word_assign_derefbit» data_to_word_assign_derefbit_v from_dataProg_env_62 -/
def from_dataProg_env_63 : sem_env v :=
  write (implode (lit "data_to_word_assign_derefbit")) data_to_word_assign_derefbit_v from_dataProg_env_62

/- HOL4: data_to_word_assign_update_v =
  Closure (merge_env from_dataProg_env_63 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Fun «v6»
                   (Con NONE
                      [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                         [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                            [Con (SOME (Long «from_wordProg» (Short «Op»)))
                               [Con (SOME (Short «Add»)) [];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_offset»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                      Con (SOME (Short «[]»)) []]]];
                             App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                             Var (Short «data_to_word_unit»)]]; Var (Short «v3»)])))))) -/
def data_to_word_assign_update_v : v :=
  Closure (merge_env from_dataProg_env_63 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v6"))
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Store_1")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_real_offset"))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v5")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v6")))]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "data_to_word_unit")))]],
                  Ident («namespace».Short (implode (lit "v3")))]))))))

/- HOL4: from_dataProg_env_64 = write «data_to_word_assign_update» data_to_word_assign_update_v from_dataProg_env_63 -/
def from_dataProg_env_64 : sem_env v :=
  write (implode (lit "data_to_word_assign_update")) data_to_word_assign_update_v from_dataProg_env_63

/- HOL4: data_to_word_assign_updatethunk_v =
  Closure (merge_env from_dataProg_env_64 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v2»
       (Fun «v5»
          (Fun «v3»
             (Fun «v6»
                (Fun «v7»
                   (Mat (Var (Short «v4»))
                      [(Pcon (SOME (Long «Ast» (Short «Evaluated»))) [],
                        Mat
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v2»)];
                                 Lit (IntLit 14)]; Lit (IntLit 1)])
                          [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                            Con NONE
                              [App Opapp
                                 [Var (Short «data_to_word_list_seq»);
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                       [Lit (IntLit 1);
                                        App Opapp
                                          [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v2»)];
                                           App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                          [Lit (IntLit 3);
                                           Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                                             [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                              Lit (IntLit 3)];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                                                [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                   [Con (SOME (Short «Add»)) [];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                         [Lit (IntLit 1)];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                            [App Opapp
                                                               [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                App Opapp
                                                                  [Var
                                                                     (Long «from_labProg»
                                                                        (Short
                                                                           «data_to_word_recordtypeconfigseldefarch_width»));
                                                                   Var (Short «v2»)]]]; Con (SOME (Short «[]»)) []]]];
                                                 App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                                    Var (Short «data_to_word_unit»)]; Con (SOME (Short «[]»)) []]]]]]];
                               Var (Short «v5»)])]);
                       (Pcon (SOME (Long «Ast» (Short «Notevaluated»))) [],
                        Con NONE
                          [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                             [Con (SOME (Long «from_wordProg» (Short «Store_1»)))
                                [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                   [Con (SOME (Short «Add»)) [];
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v2»)];
                                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                            [App Opapp
                                               [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                   Var (Short «v2»)]]]; Con (SOME (Short «[]»)) []]]];
                                 App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                              Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                 Var (Short «data_to_word_unit»)]]; Var (Short «v5»)])])))))) -/
def data_to_word_assign_updatethunk_v : v :=
  Closure (merge_env from_dataProg_env_64 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v7"))
              (Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Evaluated")))))
                      [],
                    Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Lit (IntLit (int_of_num 14))],
                          Lit (IntLit (int_of_num 1))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                              Ident («namespace».Short (implode (lit "v5")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 1)),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v6")))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 3)),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Ident («namespace».Short (implode (lit "v1")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Store_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [Lit (IntLit (int_of_num 1))],
                                                  Lit (IntLit (int_of_num 3))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Store_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [Lit (IntLit (int_of_num 1))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Const_2")))))
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "asm_arch_bytes")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v3")))],
                                                          Ident
                                                            («namespace».Short (implode (lit "data_to_word_unit")))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                              Ident («namespace».Short (implode (lit "v5")))])]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Notevaluated")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Seq_2")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Store_1")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                        Ident («namespace».Short (implode (lit "v2")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v7")))]],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "data_to_word_unit")))]],
                        Ident («namespace».Short (implode (lit "v5")))])]))))))

/- HOL4: from_dataProg_env_65 =
  write «data_to_word_assign_updatethunk» data_to_word_assign_updatethunk_v from_dataProg_env_64 -/
def from_dataProg_env_65 : sem_env v :=
  write (implode (lit "data_to_word_assign_updatethunk")) data_to_word_assign_updatethunk_v from_dataProg_env_64

/- HOL4: data_to_word_assign_updatebyte_v =
  Closure (merge_env from_dataProg_env_65 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Fun «v6»
                   (Con NONE
                      [App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 1);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_real_byte_offset»); Var (Short «v1»)];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 3);
                                   Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                     [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                     [Con (SOME (Short «Mem»))
                                        [Con (SOME (Short «Store8»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Addr»))
                                           [Lit (IntLit 1);
                                            App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v1»)]]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                         Var (Short «data_to_word_unit»)]; Con (SOME (Short «[]»)) []]]]]];
                       Var (Short «v3»)])))))) -/
def data_to_word_assign_updatebyte_v : v :=
  Closure (merge_env from_dataProg_env_65 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v6"))
              (Con none
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 1)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v4")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "data_to_word_real_byte_offset"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v5")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 3)),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 1))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                          Lit (IntLit (int_of_num 3)),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Lit (IntLit (int_of_num 1)),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                      Ident («namespace».Short (implode (lit "v1")))]]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "data_to_word_unit")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                  Ident («namespace».Short (implode (lit "v3")))]))))))

/- HOL4: from_dataProg_env_66 =
  write «data_to_word_assign_updatebyte» data_to_word_assign_updatebyte_v from_dataProg_env_65 -/
def from_dataProg_env_66 : sem_env v :=
  write (implode (lit "data_to_word_assign_updatebyte")) data_to_word_assign_updatebyte_v from_dataProg_env_65

/- HOL4: data_to_word_assign_updatebit_v =
  Closure (merge_env from_dataProg_env_66 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (Fun «v4»
             (Fun «v5»
                (Fun «v6»
                   (Con NONE
                      [App Opapp
                         [Var (Short «data_to_word_list_seq»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [Lit (IntLit 1);
                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                  [Con (SOME (Short «Add»)) [];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v1»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp [Var (Short «data_to_word_real_bit_offset»); Var (Short «v1»)];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                         Con (SOME (Short «[]»)) []]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                  [Con (SOME (Short «Mem»))
                                     [Con (SOME (Short «Load8»)) []; Lit (IntLit 3);
                                      Con (SOME (Short «Addr»))
                                        [Lit (IntLit 1);
                                         App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v1»)]]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 5);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «And»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 7)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                 [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                  Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                                               Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 7);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Or»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                 [Con (SOME (Short «And»)) [];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                          [Con (SOME (Short «Xor»)) [];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                                [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                                 Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                   [Lit (IntLit 1)];
                                                                 Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                   [Lit (IntLit 5)]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                   [Lit (IntLit (-1))]; Con (SOME (Short «[]»)) []]]];
                                                        Con (SOME (Short «[]»)) []]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                    [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                     Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                       [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                        Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                                        Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                          [Lit (IntLit 1)]];
                                                     Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 5)]];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                           [Con (SOME (Short «Mem»))
                                              [Con (SOME (Short «Store8»)) []; Lit (IntLit 7);
                                               Con (SOME (Short «Addr»))
                                                 [Lit (IntLit 1);
                                                  App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                               Var (Short «data_to_word_unit»)]; Con (SOME (Short «[]»)) []]]]]]]];
                       Var (Short «v3»)])))))) -/
def data_to_word_assign_updatebit_v : v :=
  Closure (merge_env from_dataProg_env_66 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v6"))
              (Con none
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 1)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v4")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "data_to_word_real_bit_offset"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v5")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Inst_1")))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                      Lit (IntLit (int_of_num 3)),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Lit (IntLit (int_of_num 1)),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode
                                                          (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [Lit (IntLit (int_of_num 5)),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Op")))))
                                        [Con (some («namespace».Short (implode (lit "And")))) [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 7))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lsr")))))
                                                        [],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Var_1")))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v5")))]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Lit (IntLit (int_of_num 1))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 7)),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con (some («namespace».Short (implode (lit "And")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [Lit (IntLit (int_of_num 3))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Op")))))
                                                                [Con (some («namespace».Short (implode (lit "Xor"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Shift_2")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Lsl")))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [Lit (IntLit (int_of_num 1))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [Lit (IntLit (int_of_num 5))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [Lit (IntLit (-int_of_num 1))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Shift_2")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsl")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Shift_2")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lsr")))))
                                                                [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Var_1")))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 1))]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [Lit (IntLit (int_of_num 5))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Inst_1")))))
                                            [Con (some («namespace».Short (implode (lit "Mem"))))
                                                [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                                  Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Addr"))))
                                                    [Lit (IntLit (int_of_num 1)),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                              Ident («namespace».Short (implode (lit "v1")))]]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "data_to_word_unit")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                  Ident («namespace».Short (implode (lit "v3")))]))))))

/- HOL4: from_dataProg_env_67 =
  write «data_to_word_assign_updatebit» data_to_word_assign_updatebit_v from_dataProg_env_66 -/
def from_dataProg_env_67 : sem_env v :=
  write (implode (lit "data_to_word_assign_updatebit")) data_to_word_assign_updatebit_v from_dataProg_env_66

/- HOL4: data_to_word_assign_listappend_v =
  Closure (merge_env from_dataProg_env_67 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v6»
       (Fun «v4»
          (Fun «v3»
             (Fun «v5»
                (Fun «v7»
                   (Fun «v8»
                      (Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v2»)]; Lit (IntLit 0)];
                             Lit (IntLit 2)])
                         [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v4»)]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                           Con NONE
                             [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                   [Con (SOME (Short «Some»))
                                      [Con NONE
                                         [Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                             Con (SOME (Short «[]»)) []];
                                          Con NONE
                                            [App Opapp
                                               [Var (Short «data_to_word_adjust_sets»);
                                                App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v5»)]];
                                             Con NONE
                                               [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                Con NONE [Var (Short «v6»); Var (Short «v4»)]]]]];
                                    Con (SOME (Short «Some»)) [Lit (IntLit 33)];
                                    Con (SOME (Short «::»))
                                      [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                       Con (SOME (Short «::»))
                                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                          Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                              App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])]))))))) -/
def data_to_word_assign_listappend_v : v :=
  Closure (merge_env from_dataProg_env_67 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Mat
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Lit (IntLit (int_of_num 0))],
                      Lit (IntLit (int_of_num 2))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                          Ident («namespace».Short (implode (lit "v4")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Mustterminate")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Call_1")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v3")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                          Con none
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                              Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Skip_1")))))
                                                    [],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v4")))]]]]],
                                  Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 33))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "None")))) []]],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]])])))))))

/- HOL4: from_dataProg_env_68 =
  write «data_to_word_assign_listappend» data_to_word_assign_listappend_v from_dataProg_env_67 -/
def from_dataProg_env_68 : sem_env v :=
  write (implode (lit "data_to_word_assign_listappend")) data_to_word_assign_listappend_v from_dataProg_env_67

/- HOL4: data_to_word_get_lowerbits_v =
  Closure (merge_env from_dataProg_env_68 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Short «int_bitwise_int_or»);
              App (Arith (Mod RoundDown) IntT)
                [Var (Short «v2»);
                 App Opapp
                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                    App Opapp [Var (Long «from_stackProg» (Short «data_to_word_small_shift_length»)); Var (Short «v1»)]]]];
           Lit (IntLit 1)])) -/
def data_to_word_get_lowerbits_v : v :=
  Closure (merge_env from_dataProg_env_68 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
              App (Arith (ast.Mod RoundDown) IntT)
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_stackProg"))
                              («namespace».Short (implode (lit "data_to_word_small_shift_length")))),
                          Ident («namespace».Short (implode (lit "v1")))]]]],
          Lit (IntLit (int_of_num 1))]))

/- HOL4: from_dataProg_env_69 = write «data_to_word_get_lowerbits» data_to_word_get_lowerbits_v from_dataProg_env_68 -/
def from_dataProg_env_69 : sem_env v :=
  write (implode (lit "data_to_word_get_lowerbits")) data_to_word_get_lowerbits_v from_dataProg_env_68

/- HOL4: data_to_word_assign_cons_v =
  Closure (merge_env from_dataProg_env_69 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v6»
             (Fun «v2»
                (If
                   (Log Andalso
                      (App (Test Equal IntT)
                         [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]; Lit (IntLit 0)])
                      (App (Arith Not BoolT) [App Opapp [Var (Short «backend_common_is_exn_tag»); Var (Short «v6»)]]))
                   (If
                      (App (Test (Compare Lt) IntT)
                         [Var (Short «v6»);
                          App (Arith (Div RoundDown) IntT)
                            [App Opapp
                               [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                      Var (Short «v3»)]]]; Lit (IntLit 4)]])
                      (Con NONE
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                               [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v6»)]]]; Var (Short «v5»)])
                      (Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)]))
                   (Mat
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v3»)];
                             App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v6»)]];
                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]])
                      [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                        Con NONE
                          [App Opapp
                             [Var (Short «data_to_word_list_seq»);
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                   [Lit (IntLit 1);
                                    Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                      [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                      [Lit (IntLit 3);
                                       Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]];
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «data_to_word_storeeach»); Var (Short «v3»)];
                                                Lit (IntLit 1)];
                                             Con (SOME (Short «::»))
                                               [Lit (IntLit 3);
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «map»));
                                                      Var (Short «data_to_word_adjust_var»)]; Var (Short «v2»)]]];
                                          Lit (IntLit 0)];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                                             Con (SOME (Long «from_wordProg» (Short «Op»)))
                                               [Con (SOME (Short «Or»)) [];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                     [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                        [Con (SOME (Short «Sub»)) [];
                                                         Con (SOME (Short «::»))
                                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                              [Lit (IntLit 1)];
                                                            Con (SOME (Short «::»))
                                                              [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                                 [Con (SOME (Long «from_stackProg» (Short «Currheap»)))
                                                                    []]; Con (SOME (Short «[]»)) []]]];
                                                      Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [Let (SOME «k»)
                                                           (App (Arith Sub IntT)
                                                              [App Opapp
                                                                 [Var
                                                                    (Long «from_stackProg»
                                                                       (Short «data_to_word_shift_length»));
                                                                  Var (Short «v3»)];
                                                               App Opapp
                                                                 [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v3»)]]])
                                                           (If
                                                              (App (Test (Compare Lt) IntT)
                                                                 [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                              (Var (Short «k»)))]];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_get_lowerbits»);
                                                               Var (Short «v3»)];
                                                            App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «data_to_word_ptr_bits»);
                                                                     Var (Short «v3»)]; Var (Short «v6»)];
                                                               App Opapp
                                                                 [Var (Long «List» (Short «length»)); Var (Short «v2»)]]]];
                                                      Con (SOME (Short «[]»)) []]]]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Set_1»)))
                                               [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) [];
                                                Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                  [Con (SOME (Short «Add»)) [];
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                           [App (Arith Mul IntT)
                                                              [App Opapp
                                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                  App Opapp
                                                                    [Var
                                                                       (Long «from_labProg»
                                                                          (Short
                                                                             «data_to_word_recordtypeconfigseldefarch_width»));
                                                                     Var (Short «v3»)]];
                                                               App (Arith Add IntT)
                                                                 [App Opapp
                                                                    [Var (Long «List» (Short «length»));
                                                                     Var (Short «v2»)]; Lit (IntLit 1)]]];
                                                         Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []]]]]]];
                           Var (Short «v5»)])])))))) -/
def data_to_word_assign_cons_v : v :=
  Closure (merge_env from_dataProg_env_69 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v2"))
            (If
              (Log Andalso
                (App (Test ast.Equal IntT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Lit (IntLit (int_of_num 0))])
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "backend_common_is_exn_tag"))),
                        Ident («namespace».Short (implode (lit "v6")))]]))
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v6"))),
                    App (Arith (ast.Div RoundDown) IntT)
                      [App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                    Ident («namespace».Short (implode (lit "v3")))]]],
                        Lit (IntLit (int_of_num 4))]])
                (Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [App (Arith ast.Mul IntT)
                              [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v6")))]]],
                    Ident («namespace».Short (implode (lit "v5")))])
                (Con none
                  [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                    Ident («namespace».Short (implode (lit "v5")))]))
              (Mat
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v6")))]],
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v2")))]])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                        Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                    Con none
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 1)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Lookup")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_stackProg"))
                                              («namespace».Short (implode (lit "Nextfree")))))
                                          []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Assign")))))
                                      [Lit (IntLit (int_of_num 3)),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_storeeach"))),
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (IntLit (int_of_num 3)),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var")))],
                                                        Ident («namespace».Short (implode (lit "v2")))]]],
                                            Lit (IntLit (int_of_num 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Shift_2")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lsl")))))
                                                              [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Var_1")))))
                                                                      [Lit (IntLit (int_of_num 1))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lookup")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_stackProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Currheap")))))
                                                                              []],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [Let (some (implode (lit "k")))
                                                                  (App (Arith ast.Sub IntT)
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_stackProg"))
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "data_to_word_shift_length")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Long
                                                                              (implode (lit "from_labProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "asm_arch_shift")))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit
                                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))]]])
                                                                  (If
                                                                    (App (Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (Lit (IntLit (int_of_num 0)))
                                                                    (Ident («namespace».Short (implode (lit "k")))))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Const_2")))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "data_to_word_get_lowerbits"))),
                                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "data_to_word_ptr_bits"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v6")))],
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v2")))]]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Set_1")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_stackProg"))
                                                          («namespace».Short (implode (lit "Nextfree")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Op")))))
                                                      [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "Var_1")))))
                                                              [Lit (IntLit (int_of_num 1))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [App (Arith ast.Mul IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Long
                                                                                (implode (lit "from_labProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "asm_arch_bytes")))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))]],
                                                                        App (Arith ast.Add IntT)
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "length")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))],
                                                                            Lit (IntLit (int_of_num 1))]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                        Ident («namespace».Short (implode (lit "v5")))])]))))))

/- HOL4: from_dataProg_env_70 = write «data_to_word_assign_cons» data_to_word_assign_cons_v from_dataProg_env_69 -/
def from_dataProg_env_70 : sem_env v :=
  write (implode (lit "data_to_word_assign_cons")) data_to_word_assign_cons_v from_dataProg_env_69

/- HOL4: data_to_word_assign_mutcons_v =
  Closure (merge_env from_dataProg_env_70 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v6»
             (Fun «v2»
                (Mat
                   (App Opapp
                      [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefgc_kind»)); Var (Short «v3»)])
                   [(Pcon (SOME (Long «from_labProg» (Short «None_1»))) [],
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «data_to_word_assign_cons»); Var (Short «v3»)]; Var (Short «v5»)];
                              Var (Short «v4»)]; Var (Short «v6»)]; Var (Short «v2»)]);
                    (Pcon (SOME (Long «from_labProg» (Short «Simple»))) [],
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «data_to_word_assign_cons»); Var (Short «v3»)]; Var (Short «v5»)];
                              Var (Short «v4»)]; Var (Short «v6»)]; Var (Short «v2»)]);
                    (Pcon (SOME (Long «from_labProg» (Short «Generational»))) [Pvar «v1»],
                     Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v5»)])]))))) -/
def data_to_word_assign_mutcons_v : v :=
  Closure (merge_env from_dataProg_env_70 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v2"))
            (Mat
              (App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefgc_kind")))),
                  Ident («namespace».Short (implode (lit "v3")))])
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_assign_cons"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple")))))
                    [],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_assign_cons"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v2")))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "Generational")))))
                    [Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                      Ident («namespace».Short (implode (lit "v5")))])])))))

/- HOL4: from_dataProg_env_71 = write «data_to_word_assign_mutcons» data_to_word_assign_mutcons_v from_dataProg_env_70 -/
def from_dataProg_env_71 : sem_env v :=
  write (implode (lit "data_to_word_assign_mutcons")) data_to_word_assign_mutcons_v from_dataProg_env_70

/- HOL4: data_to_word_silentffi_v =
  Closure (merge_env from_dataProg_env_71 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefcall_empty_ffi»));
                 Var (Short «v1»)])
             (App Opapp
                [Var (Short «data_to_word_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                      [Var (Short «v2»); Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [Lit (IntLit 7);
                          Con (SOME (Long «from_wordProg» (Short «Op»)))
                            [Con (SOME (Short «Sub»)) [];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                  [Con (SOME (Long «from_stackProg» (Short «Nextfree»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                     [Con (SOME (Long «from_stackProg» (Short «Currheap»))) []];
                                   Con (SOME (Short «[]»)) []]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 9);
                             Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                               [Con (SOME (Long «from_stackProg» (Short «Heaplength»))) []]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «from_wordProg» (Short «Ffi»)))
                               [Lit (StrLit «»); Lit (IntLit 7); Var (Short «v2»); Lit (IntLit 9); Var (Short «v2»);
                                Var (Short «v3»)]; Con (SOME (Short «[]»)) []]]]]])
             (Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [])))) -/
def data_to_word_silentffi_v : v :=
  Closure (merge_env from_dataProg_env_71 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [Ident
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefcall_empty_ffi")))),
              Ident («namespace».Short (implode (lit "v1")))])
          (App Opapp
            [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Const_2")))))
                        [Lit (IntLit (int_of_num 0))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 7)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Lookup")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_stackProg"))
                                            («namespace».Short (implode (lit "Nextfree")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Lookup")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_stackProg"))
                                                («namespace».Short (implode (lit "Currheap")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [Lit (IntLit (int_of_num 9)),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Lookup")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_stackProg"))
                                        («namespace».Short (implode (lit "Heaplength")))))
                                    []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Ffi")))))
                                [Lit (StrLit (implode [])), Lit (IntLit (int_of_num 7)),
                                  Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9)),
                                  Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
          (Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Skip_1")))))
            []))))

/- HOL4: from_dataProg_env_72 = write «data_to_word_silentffi» data_to_word_silentffi_v from_dataProg_env_71 -/
def from_dataProg_env_72 : sem_env v :=
  write (implode (lit "data_to_word_silentffi")) data_to_word_silentffi_v from_dataProg_env_71

/- HOL4: data_to_word_assign_configgc_v =
  Closure (merge_env from_dataProg_env_72 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v5»
       (Fun «v3»
          (Fun «v2»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (Con NONE
                         [App Opapp
                            [Var (Short «data_to_word_list_seq»);
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_silentffi»); Var (Short «v1»)];
                                      Lit (IntLit 3)];
                                   App Opapp
                                     [Var (Short «data_to_word_adjust_sets»);
                                      App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v4»)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Alloc»)))
                                        [Lit (IntLit 1);
                                         App Opapp
                                           [Var (Short «data_to_word_adjust_sets»);
                                            App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v4»)]]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_silentffi»); Var (Short «v1»)];
                                               Lit (IntLit 3)];
                                            App Opapp
                                              [Var (Short «data_to_word_adjust_sets»);
                                               App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v4»)]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []]]]]]]; Var (Short «v3»)]))))))) -/
def data_to_word_assign_configgc_v : v :=
  Closure (merge_env from_dataProg_env_72 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v7"))
                (Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_silentffi"))),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (IntLit (int_of_num 3))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 1)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Alloc")))))
                                      [Lit (IntLit (int_of_num 1)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                                Ident («namespace».Short (implode (lit "v4")))]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_silentffi"))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (IntLit (int_of_num 3))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Assign")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    Ident («namespace».Short (implode (lit "v3")))])))))))

/- HOL4: from_dataProg_env_73 = write «data_to_word_assign_configgc» data_to_word_assign_configgc_v from_dataProg_env_72 -/
def from_dataProg_env_73 : sem_env v :=
  write (implode (lit "data_to_word_assign_configgc")) data_to_word_assign_configgc_v from_dataProg_env_72

end from_dataProg
