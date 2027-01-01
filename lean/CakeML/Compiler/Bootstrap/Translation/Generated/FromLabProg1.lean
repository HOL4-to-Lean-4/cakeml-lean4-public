import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.MonadicEnc64
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_labProg
open HOL
open ag32Prog (ASM_ADDR_TYPE ASM_ASM_TYPE ASM_CMP_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open asm (Inst Skip addr asm cmp inst memop reg_imm)
open ast (Aalloc Andalso App Arith Asub Atapp Aupdate BoolT Compare Con Equality Fun Ident If IntLit IntT Leq Let Letrec ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit Test Word8 arith ast_t div_round exp lop op opb pat prim_type test)
open backend_common (metadata)
open explorerProg (BACKEND_COMMON_METADATA_TYPE explorerProg_env_103)
open labLang (Asm Asmi Call CallFFI Halt Install Jump JumpCmp Lab LabAsm Label LocValue Section ShareMem asm_or_shmem asm_with_lab lab line sec)
open lab_to_target (ffi_offset)
open ml_monadBase (M_failure M_success exc)
open ml_monad_translator (handle_all)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (CHAR INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open monadic_enc64 (enc_state_64 ienc_state_64 state_exn_64)
open semanticPrimitives (Closure Conv ExnStamp Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: from_labProg_env =
  write_cons «M_failure» (1,TypeStamp «M_failure» 101 1)
    (write_cons «M_success» (1,TypeStamp «M_success» 101 0) explorerProg_env_103) -/
def from_labProg_env : sem_env v :=
  write_cons (implode (lit "M_failure")) (1, TypeStamp (implode (lit "M_failure")) 101 1)
    (write_cons (implode (lit "M_success")) (1, TypeStamp (implode (lit "M_success")) 101 0) explorerProg_env_103)

/- HOL4: from_labProg_env_0 =
  write_cons «Arch64» (0,TypeStamp «Arch64» 102 1) (write_cons «Arch32» (0,TypeStamp «Arch32» 102 0) empty_env) -/
def from_labProg_env_0 : sem_env v :=
  write_cons (implode (lit "Arch64")) (0, TypeStamp (implode (lit "Arch64")) 102 1)
    (write_cons (implode (lit "Arch32")) (0, TypeStamp (implode (lit "Arch32")) 102 0) empty_env)

/- HOL4: asm_arch_width_bits_v =
  Closure (merge_env from_labProg_env_0 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Arch32»)) [],Lit (IntLit 32)); (Pcon (SOME (Short «Arch64»)) [],Lit (IntLit 64))]) -/
def asm_arch_width_bits_v : v :=
  Closure (merge_env from_labProg_env_0 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Arch32")))) [], Lit (IntLit (int_of_num 32))),
        (Pcon (some («namespace».Short (implode (lit "Arch64")))) [], Lit (IntLit (int_of_num 64)))])

/- HOL4: from_labProg_env_1 = write «asm_arch_width_bits» asm_arch_width_bits_v from_labProg_env_0 -/
def from_labProg_env_1 : sem_env v :=
  write (implode (lit "asm_arch_width_bits")) asm_arch_width_bits_v from_labProg_env_0

/- HOL4: asm_arch_bytes_v =
  Closure (merge_env from_labProg_env_1 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Arch32»)) [],Lit (IntLit 4)); (Pcon (SOME (Short «Arch64»)) [],Lit (IntLit 8))]) -/
def asm_arch_bytes_v : v :=
  Closure (merge_env from_labProg_env_1 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Arch32")))) [], Lit (IntLit (int_of_num 4))),
        (Pcon (some («namespace».Short (implode (lit "Arch64")))) [], Lit (IntLit (int_of_num 8)))])

/- HOL4: from_labProg_env_2 = write «asm_arch_bytes» asm_arch_bytes_v from_labProg_env_1 -/
def from_labProg_env_2 : sem_env v :=
  write (implode (lit "asm_arch_bytes")) asm_arch_bytes_v from_labProg_env_1

/- HOL4: asm_arch_shift_v =
  Closure (merge_env from_labProg_env_2 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Arch32»)) [],Lit (IntLit 2)); (Pcon (SOME (Short «Arch64»)) [],Lit (IntLit 3))]) -/
def asm_arch_shift_v : v :=
  Closure (merge_env from_labProg_env_2 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Arch32")))) [], Lit (IntLit (int_of_num 2))),
        (Pcon (some («namespace».Short (implode (lit "Arch64")))) [], Lit (IntLit (int_of_num 3)))])

/- HOL4: from_labProg_env_3 = write «asm_arch_shift» asm_arch_shift_v from_labProg_env_2 -/
def from_labProg_env_3 : sem_env v :=
  write (implode (lit "asm_arch_shift")) asm_arch_shift_v from_labProg_env_2

/- HOL4: asm_offset_ok_v =
  Closure (merge_env from_labProg_env_3 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v6»
       (Fun «v5»
          (Let (SOME «v3») (Var (Short «v6»))
             (Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Log Andalso
                    (Log Andalso (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v5»)])
                       (App (Test (Compare Leq) IntT) [Var (Short «v5»); Var (Short «v1»)]))
                    (App (Test Equal IntT)
                       [App (Arith (Mod RoundDown) IntT)
                          [Var (Short «v5»);
                           App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v4»)]]; Lit (IntLit 0)]))])))) -/
def asm_offset_ok_v : v :=
  Closure (merge_env from_labProg_env_3 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Let (some (implode (lit "v3"))) (Ident («namespace».Short (implode (lit "v6"))))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Andalso
                  (Log Andalso
                    (App (Test (Compare Leq) IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v5")))])
                    (App (Test (Compare Leq) IntT)
                      [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]))
                  (App (Test ast.Equal IntT)
                    [App (Arith (ast.Mod RoundDown) IntT)
                        [Ident («namespace».Short (implode (lit "v5"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                              Ident («namespace».Short (implode (lit "v4")))]],
                      Lit (IntLit (int_of_num 0))]))]))))

/- HOL4: from_labProg_env_4 = write «asm_offset_ok» asm_offset_ok_v from_labProg_env_3 -/
def from_labProg_env_4 : sem_env v := write (implode (lit "asm_offset_ok")) asm_offset_ok_v from_labProg_env_3

/- HOL4: from_labProg_env_5 =
  write_cons «Fail_1» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 14) from_labProg_env_4 -/
def from_labProg_env_5 : sem_env v :=
  write_cons (implode (lit "Fail_1"))
    (LENGTH [Atapp [Atapp [] («namespace».Short (implode (lit "char")))] («namespace».Short (implode (lit "list")))],
      ExnStamp 14)
    from_labProg_env_4

/- HOL4: monadic_enc_hash_reg_imm_v =
  Closure (merge_env from_labProg_env_5 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],Var (Short «v1»));
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],
            App (Arith Add IntT)
              [Lit (IntLit 67);
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v2»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v3»)]])])) -/
def monadic_enc_hash_reg_imm_v : v :=
  Closure (merge_env from_labProg_env_5 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1")))),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 67)),
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v2"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v3")))]])]))

/- HOL4: from_labProg_env_6 = write «monadic_enc_hash_reg_imm» monadic_enc_hash_reg_imm_v from_labProg_env_5 -/
def from_labProg_env_6 : sem_env v :=
  write (implode (lit "monadic_enc_hash_reg_imm")) monadic_enc_hash_reg_imm_v from_labProg_env_5

/- HOL4: monadic_enc_hash_binop_v =
  Closure (merge_env from_labProg_env_6 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Add»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Sub»)) [],Lit (IntLit 1));
        (Pcon (SOME (Short «And»)) [],Lit (IntLit 2)); (Pcon (SOME (Short «Or»)) [],Lit (IntLit 3));
        (Pcon (SOME (Short «Xor»)) [],Lit (IntLit 4))]) -/
def monadic_enc_hash_binop_v : v :=
  Closure (merge_env from_labProg_env_6 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Add")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Sub")))) [], Lit (IntLit (int_of_num 1))),
        (Pcon (some («namespace».Short (implode (lit "And")))) [], Lit (IntLit (int_of_num 2))),
        (Pcon (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 3))),
        (Pcon (some («namespace».Short (implode (lit "Xor")))) [], Lit (IntLit (int_of_num 4)))])

/- HOL4: from_labProg_env_7 = write «monadic_enc_hash_binop» monadic_enc_hash_binop_v from_labProg_env_6 -/
def from_labProg_env_7 : sem_env v :=
  write (implode (lit "monadic_enc_hash_binop")) monadic_enc_hash_binop_v from_labProg_env_6

/- HOL4: monadic_enc_hash_cmp_v =
  Closure (merge_env from_labProg_env_7 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Equal_1»)) [],Lit (IntLit 5)); (Pcon (SOME (Short «Lower»)) [],Lit (IntLit 6));
        (Pcon (SOME (Short «Less_1»)) [],Lit (IntLit 7)); (Pcon (SOME (Short «Test»)) [],Lit (IntLit 8));
        (Pcon (SOME (Short «Notequal»)) [],Lit (IntLit 9)); (Pcon (SOME (Short «Notlower»)) [],Lit (IntLit 10));
        (Pcon (SOME (Short «Notless»)) [],Lit (IntLit 11)); (Pcon (SOME (Short «Nottest»)) [],Lit (IntLit 12))]) -/
def monadic_enc_hash_cmp_v : v :=
  Closure (merge_env from_labProg_env_7 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 5))),
        (Pcon (some («namespace».Short (implode (lit "Lower")))) [], Lit (IntLit (int_of_num 6))),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [], Lit (IntLit (int_of_num 7))),
        (Pcon (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 8))),
        (Pcon (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 9))),
        (Pcon (some («namespace».Short (implode (lit "Notlower")))) [], Lit (IntLit (int_of_num 10))),
        (Pcon (some («namespace».Short (implode (lit "Notless")))) [], Lit (IntLit (int_of_num 11))),
        (Pcon (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 12)))])

/- HOL4: from_labProg_env_8 = write «monadic_enc_hash_cmp» monadic_enc_hash_cmp_v from_labProg_env_7 -/
def from_labProg_env_8 : sem_env v :=
  write (implode (lit "monadic_enc_hash_cmp")) monadic_enc_hash_cmp_v from_labProg_env_7

/- HOL4: monadic_enc_hash_shift_v =
  Closure (merge_env from_labProg_env_8 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],Lit (IntLit 13));
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],Lit (IntLit 14));
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],Lit (IntLit 15));
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Lit (IntLit 16))]) -/
def monadic_enc_hash_shift_v : v :=
  Closure (merge_env from_labProg_env_8 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Lit (IntLit (int_of_num 13))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Lit (IntLit (int_of_num 14))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Lit (IntLit (int_of_num 15))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Lit (IntLit (int_of_num 16)))])

/- HOL4: from_labProg_env_9 = write «monadic_enc_hash_shift» monadic_enc_hash_shift_v from_labProg_env_8 -/
def from_labProg_env_9 : sem_env v :=
  write (implode (lit "monadic_enc_hash_shift")) monadic_enc_hash_shift_v from_labProg_env_8

/- HOL4: monadic_enc_hash_arith_v =
  Closure (merge_env from_labProg_env_9 (merge_env from_labProg_env init_env)) «v41»
    (Fun «v42»
       (Mat (Var (Short «v42»))
          [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31);
                              App (Arith Add IntT)
                                [Lit (IntLit 651); App Opapp [Var (Short «monadic_enc_hash_binop»); Var (Short «v4»)]]];
                           Var (Short «v3»)]]; Var (Short «v2»)]];
               App Opapp [App Opapp [Var (Short «monadic_enc_hash_reg_imm»); Var (Short «v41»)]; Var (Short «v1»)]]);
           (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31);
                              App (Arith Add IntT)
                                [Lit (IntLit 682); App Opapp [Var (Short «monadic_enc_hash_shift»); Var (Short «v8»)]]];
                           Var (Short «v7»)]]; Var (Short «v6»)]];
               App Opapp [App Opapp [Var (Short «monadic_enc_hash_reg_imm»); Var (Short «v41»)]; Var (Short «v5»)]]);
           (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 713); Var (Short «v11»)]];
                     Var (Short «v10»)]]; Var (Short «v9»)]);
           (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 744); Var (Short «v15»)]];
                           Var (Short «v14»)]]; Var (Short «v13»)]]; Var (Short «v12»)]);
           (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31);
                              App (Arith Add IntT)
                                [App (Arith Mul IntT)
                                   [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 775); Var (Short «v20»)]];
                                 Var (Short «v19»)]]; Var (Short «v18»)]]; Var (Short «v17»)]]; Var (Short «v16»)]);
           (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 806); Var (Short «v24»)]];
                           Var (Short «v23»)]]; Var (Short «v22»)]]; Var (Short «v21»)]);
           (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 837); Var (Short «v28»)]];
                           Var (Short «v27»)]]; Var (Short «v26»)]]; Var (Short «v25»)]);
           (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 868); Var (Short «v32»)]];
                           Var (Short «v31»)]]; Var (Short «v30»)]]; Var (Short «v29»)]);
           (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1798); Var (Short «v36»)]];
                           Var (Short «v35»)]]; Var (Short «v34»)]]; Var (Short «v33»)]);
           (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1829); Var (Short «v40»)]];
                           Var (Short «v39»)]]; Var (Short «v38»)]]; Var (Short «v37»)])])) -/
def monadic_enc_hash_arith_v : v :=
  Closure (merge_env from_labProg_env_9 (merge_env from_labProg_env init_env)) (implode (lit "v41"))
    (Fun (implode (lit "v42"))
      (Mat (Ident («namespace».Short (implode (lit "v42"))))
        [(Pcon (some («namespace».Short (implode (lit "Binop"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 651)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "monadic_enc_hash_binop"))),
                                            Ident («namespace».Short (implode (lit "v4")))]]],
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Ident («namespace».Short (implode (lit "v2")))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "monadic_enc_hash_reg_imm"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 682)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "monadic_enc_hash_shift"))),
                                            Ident («namespace».Short (implode (lit "v8")))]]],
                                Ident («namespace».Short (implode (lit "v7")))]],
                        Ident («namespace».Short (implode (lit "v6")))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "monadic_enc_hash_reg_imm"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v5")))]]),
          (Pcon (some («namespace».Short (implode (lit "Div_1"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [Lit (IntLit (int_of_num 713)), Ident («namespace».Short (implode (lit "v11")))]],
                        Ident («namespace».Short (implode (lit "v10")))]],
                Ident («namespace».Short (implode (lit "v9")))]),
          (Pcon (some («namespace».Short (implode (lit "Longmul"))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                Pvar (implode (lit "v12"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 744)), Ident («namespace».Short (implode (lit "v15")))]],
                                Ident («namespace».Short (implode (lit "v14")))]],
                        Ident («namespace».Short (implode (lit "v13")))]],
                Ident («namespace».Short (implode (lit "v12")))]),
          (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [App (Arith ast.Mul IntT)
                                          [Lit (IntLit (int_of_num 31)),
                                            App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 775)),
                                                Ident («namespace».Short (implode (lit "v20")))]],
                                        Ident («namespace».Short (implode (lit "v19")))]],
                                Ident («namespace».Short (implode (lit "v18")))]],
                        Ident («namespace».Short (implode (lit "v17")))]],
                Ident («namespace».Short (implode (lit "v16")))]),
          (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                Pvar (implode (lit "v21"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 806)), Ident («namespace».Short (implode (lit "v24")))]],
                                Ident («namespace».Short (implode (lit "v23")))]],
                        Ident («namespace».Short (implode (lit "v22")))]],
                Ident («namespace».Short (implode (lit "v21")))]),
          (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                Pvar (implode (lit "v25"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 837)), Ident («namespace».Short (implode (lit "v28")))]],
                                Ident («namespace».Short (implode (lit "v27")))]],
                        Ident («namespace».Short (implode (lit "v26")))]],
                Ident («namespace».Short (implode (lit "v25")))]),
          (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                Pvar (implode (lit "v29"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 868)), Ident («namespace».Short (implode (lit "v32")))]],
                                Ident («namespace».Short (implode (lit "v31")))]],
                        Ident («namespace».Short (implode (lit "v30")))]],
                Ident («namespace».Short (implode (lit "v29")))]),
          (Pcon (some («namespace».Short (implode (lit "Imul"))))
              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                Pvar (implode (lit "v33"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 1798)),
                                        Ident («namespace».Short (implode (lit "v36")))]],
                                Ident («namespace».Short (implode (lit "v35")))]],
                        Ident («namespace».Short (implode (lit "v34")))]],
                Ident («namespace».Short (implode (lit "v33")))]),
          (Pcon (some («namespace».Short (implode (lit "Idiv"))))
              [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                Pvar (implode (lit "v37"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 1829)),
                                        Ident («namespace».Short (implode (lit "v40")))]],
                                Ident («namespace».Short (implode (lit "v39")))]],
                        Ident («namespace».Short (implode (lit "v38")))]],
                Ident («namespace».Short (implode (lit "v37")))])]))

/- HOL4: from_labProg_env_10 = write «monadic_enc_hash_arith» monadic_enc_hash_arith_v from_labProg_env_9 -/
def from_labProg_env_10 : sem_env v :=
  write (implode (lit "monadic_enc_hash_arith")) monadic_enc_hash_arith_v from_labProg_env_9

/- HOL4: monadic_enc_hash_memop_v =
  Closure (merge_env from_labProg_env_10 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Load»)) [],Lit (IntLit 17)); (Pcon (SOME (Short «Load8»)) [],Lit (IntLit 18));
        (Pcon (SOME (Short «Load16»)) [],Lit (IntLit 57)); (Pcon (SOME (Short «Load32»)) [],Lit (IntLit 56));
        (Pcon (SOME (Short «Store»)) [],Lit (IntLit 19)); (Pcon (SOME (Short «Store8»)) [],Lit (IntLit 20));
        (Pcon (SOME (Short «Store16»)) [],Lit (IntLit 57)); (Pcon (SOME (Short «Store32»)) [],Lit (IntLit 56))]) -/
def monadic_enc_hash_memop_v : v :=
  Closure (merge_env from_labProg_env_10 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 17))),
        (Pcon (some («namespace».Short (implode (lit "Load8")))) [], Lit (IntLit (int_of_num 18))),
        (Pcon (some («namespace».Short (implode (lit "Load16")))) [], Lit (IntLit (int_of_num 57))),
        (Pcon (some («namespace».Short (implode (lit "Load32")))) [], Lit (IntLit (int_of_num 56))),
        (Pcon (some («namespace».Short (implode (lit "Store")))) [], Lit (IntLit (int_of_num 19))),
        (Pcon (some («namespace».Short (implode (lit "Store8")))) [], Lit (IntLit (int_of_num 20))),
        (Pcon (some («namespace».Short (implode (lit "Store16")))) [], Lit (IntLit (int_of_num 57))),
        (Pcon (some («namespace».Short (implode (lit "Store32")))) [], Lit (IntLit (int_of_num 56)))])

/- HOL4: from_labProg_env_11 = write «monadic_enc_hash_memop» monadic_enc_hash_memop_v from_labProg_env_10 -/
def from_labProg_env_11 : sem_env v :=
  write (implode (lit "monadic_enc_hash_memop")) monadic_enc_hash_memop_v from_labProg_env_10

/- HOL4: monadic_enc_hash_fp_v =
  Closure (merge_env from_labProg_env_11 (merge_env from_labProg_env init_env)) «v43»
    (Mat (Var (Short «v43»))
       [(Pcon (SOME (Short «Fpless»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 899); Var (Short «v3»)]];
                  Var (Short «v2»)]]; Var (Short «v1»)]);
        (Pcon (SOME (Short «Fplessequal»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 930); Var (Short «v6»)]];
                  Var (Short «v5»)]]; Var (Short «v4»)]);
        (Pcon (SOME (Short «Fpequal»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 961); Var (Short «v9»)]];
                  Var (Short «v8»)]]; Var (Short «v7»)]);
        (Pcon (SOME (Short «Fpabs»)) [Pvar «v11»; Pvar «v10»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 992); Var (Short «v11»)]];
            Var (Short «v10»)]);
        (Pcon (SOME (Short «Fpneg»)) [Pvar «v13»; Pvar «v12»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1023); Var (Short «v13»)]];
            Var (Short «v12»)]);
        (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v15»; Pvar «v14»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1054); Var (Short «v15»)]];
            Var (Short «v14»)]);
        (Pcon (SOME (Short «Fpadd»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1085); Var (Short «v18»)]];
                  Var (Short «v17»)]]; Var (Short «v16»)]);
        (Pcon (SOME (Short «Fpsub»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1116); Var (Short «v21»)]];
                  Var (Short «v20»)]]; Var (Short «v19»)]);
        (Pcon (SOME (Short «Fpmul»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1147); Var (Short «v24»)]];
                  Var (Short «v23»)]]; Var (Short «v22»)]);
        (Pcon (SOME (Short «Fpdiv»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1178); Var (Short «v27»)]];
                  Var (Short «v26»)]]; Var (Short «v25»)]);
        (Pcon (SOME (Short «Fpfma»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1209); Var (Short «v30»)]];
                  Var (Short «v29»)]]; Var (Short «v28»)]);
        (Pcon (SOME (Short «Fpmov»)) [Pvar «v32»; Pvar «v31»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1240); Var (Short «v32»)]];
            Var (Short «v31»)]);
        (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1271); Var (Short «v35»)]];
                  Var (Short «v34»)]]; Var (Short «v33»)]);
        (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
         App (Arith Add IntT)
           [App (Arith Mul IntT)
              [Lit (IntLit 31);
               App (Arith Add IntT)
                 [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1302); Var (Short «v38»)]];
                  Var (Short «v37»)]]; Var (Short «v36»)]);
        (Pcon (SOME (Short «Fptoint»)) [Pvar «v40»; Pvar «v39»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1333); Var (Short «v40»)]];
            Var (Short «v39»)]);
        (Pcon (SOME (Short «Fpfromint»)) [Pvar «v42»; Pvar «v41»],
         App (Arith Add IntT)
           [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1364); Var (Short «v42»)]];
            Var (Short «v41»)])]) -/
def monadic_enc_hash_fp_v : v :=
  Closure (merge_env from_labProg_env_11 (merge_env from_labProg_env init_env)) (implode (lit "v43"))
    (Mat (Ident («namespace».Short (implode (lit "v43"))))
      [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 899)), Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))]],
              Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 930)), Ident («namespace».Short (implode (lit "v6")))]],
                      Ident («namespace».Short (implode (lit "v5")))]],
              Ident («namespace».Short (implode (lit "v4")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 961)), Ident («namespace».Short (implode (lit "v9")))]],
                      Ident («namespace».Short (implode (lit "v8")))]],
              Ident («namespace».Short (implode (lit "v7")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 992)), Ident («namespace».Short (implode (lit "v11")))]],
              Ident («namespace».Short (implode (lit "v10")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1023)), Ident («namespace».Short (implode (lit "v13")))]],
              Ident («namespace».Short (implode (lit "v12")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1054)), Ident («namespace».Short (implode (lit "v15")))]],
              Ident («namespace».Short (implode (lit "v14")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1085)), Ident («namespace».Short (implode (lit "v18")))]],
                      Ident («namespace».Short (implode (lit "v17")))]],
              Ident («namespace».Short (implode (lit "v16")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1116)), Ident («namespace».Short (implode (lit "v21")))]],
                      Ident («namespace».Short (implode (lit "v20")))]],
              Ident («namespace».Short (implode (lit "v19")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1147)), Ident («namespace».Short (implode (lit "v24")))]],
                      Ident («namespace».Short (implode (lit "v23")))]],
              Ident («namespace».Short (implode (lit "v22")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1178)), Ident («namespace».Short (implode (lit "v27")))]],
                      Ident («namespace».Short (implode (lit "v26")))]],
              Ident («namespace».Short (implode (lit "v25")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1209)), Ident («namespace».Short (implode (lit "v30")))]],
                      Ident («namespace».Short (implode (lit "v29")))]],
              Ident («namespace».Short (implode (lit "v28")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1240)), Ident («namespace».Short (implode (lit "v32")))]],
              Ident («namespace».Short (implode (lit "v31")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1271)), Ident («namespace».Short (implode (lit "v35")))]],
                      Ident («namespace».Short (implode (lit "v34")))]],
              Ident («namespace».Short (implode (lit "v33")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1302)), Ident («namespace».Short (implode (lit "v38")))]],
                      Ident («namespace».Short (implode (lit "v37")))]],
              Ident («namespace».Short (implode (lit "v36")))]),
        (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1333)), Ident («namespace».Short (implode (lit "v40")))]],
              Ident («namespace».Short (implode (lit "v39")))]),
        (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
          App (Arith ast.Add IntT)
            [App (Arith ast.Mul IntT)
                [Lit (IntLit (int_of_num 31)),
                  App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1364)), Ident («namespace».Short (implode (lit "v42")))]],
              Ident («namespace».Short (implode (lit "v41")))])])

/- HOL4: from_labProg_env_12 = write «monadic_enc_hash_fp» monadic_enc_hash_fp_v from_labProg_env_11 -/
def from_labProg_env_12 : sem_env v :=
  write (implode (lit "monadic_enc_hash_fp")) monadic_enc_hash_fp_v from_labProg_env_11

/- HOL4: monadic_enc_hash_inst_v =
  Closure (merge_env from_labProg_env_12 (merge_env from_labProg_env init_env)) «v10»
    (Fun «v11»
       (Mat (Var (Short «v11»))
          [(Pcon (SOME (Short «Skip»)) [],Lit (IntLit 45));
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            App (Arith Add IntT)
              [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1426); Var (Short «v2»)]];
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v1»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v10»)]]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v3»],
            App (Arith Add IntT)
              [Lit (IntLit 1457);
               App Opapp [App Opapp [Var (Short «monadic_enc_hash_arith»); Var (Short «v10»)]; Var (Short «v3»)]]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v5»; Pvar «v4»],
                App (Arith Add IntT)
                  [App (Arith Mul IntT)
                     [Lit (IntLit 31);
                      App (Arith Add IntT)
                        [App (Arith Mul IntT)
                           [Lit (IntLit 31);
                            App (Arith Add IntT)
                              [App (Arith Mul IntT)
                                 [Lit (IntLit 31);
                                  App (Arith Add IntT)
                                    [Lit (IntLit 1488);
                                     App Opapp [Var (Short «monadic_enc_hash_memop»); Var (Short «v8»)]]];
                               Var (Short «v7»)]]; Var (Short «v5»)]];
                   App (Arith (Mod RoundDown) IntT)
                     [Let (SOME «k») (Var (Short «v4»))
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                           (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
                      Var (Short «v10»)]])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v9»],
            App (Arith Add IntT) [Lit (IntLit 1519); App Opapp [Var (Short «monadic_enc_hash_fp»); Var (Short «v9»)]])])) -/
def monadic_enc_hash_inst_v : v :=
  Closure (merge_env from_labProg_env_12 (merge_env from_labProg_env init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Ident («namespace».Short (implode (lit "v11"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [], Lit (IntLit (int_of_num 45))),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [Lit (IntLit (int_of_num 1426)), Ident («namespace».Short (implode (lit "v2")))]],
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v1"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v10")))]]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v3"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1457)),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "monadic_enc_hash_arith"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "v3")))]]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  App (Arith ast.Add IntT)
                    [App (Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 31)),
                          App (Arith ast.Add IntT)
                            [App (Arith ast.Mul IntT)
                                [Lit (IntLit (int_of_num 31)),
                                  App (Arith ast.Add IntT)
                                    [App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 31)),
                                          App (Arith ast.Add IntT)
                                            [Lit (IntLit (int_of_num 1488)),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "monadic_enc_hash_memop"))),
                                                  Ident («namespace».Short (implode (lit "v8")))]]],
                                      Ident («namespace».Short (implode (lit "v7")))]],
                              Ident («namespace».Short (implode (lit "v5")))]],
                      App (Arith (ast.Mod RoundDown) IntT)
                        [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v4"))))
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (App (Arith ast.Sub IntT)
                                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                              (Ident («namespace».Short (implode (lit "k"))))),
                          Ident («namespace».Short (implode (lit "v10")))]])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v9"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1519)),
                App Opapp
                  [Ident («namespace».Short (implode (lit "monadic_enc_hash_fp"))),
                    Ident («namespace».Short (implode (lit "v9")))]])]))

/- HOL4: from_labProg_env_13 = write «monadic_enc_hash_inst» monadic_enc_hash_inst_v from_labProg_env_12 -/
def from_labProg_env_13 : sem_env v :=
  write (implode (lit "monadic_enc_hash_inst")) monadic_enc_hash_inst_v from_labProg_env_12

/- HOL4: monadic_enc_hash_asm_v =
  Closure (merge_env from_labProg_env_13 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Inst»)) [Pvar «v1»],
            App (Arith Add IntT)
              [Lit (IntLit 1550);
               App Opapp [App Opapp [Var (Short «monadic_enc_hash_inst»); Var (Short «v11»)]; Var (Short «v1»)]]);
           (Pcon (SOME (Short «Jump_1»)) [Pvar «v2»],
            App (Arith Add IntT)
              [Lit (IntLit 1581);
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v2»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v11»)]]);
           (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
            App (Arith Add IntT)
              [App (Arith Mul IntT)
                 [Lit (IntLit 31);
                  App (Arith Add IntT)
                    [App (Arith Mul IntT)
                       [Lit (IntLit 31);
                        App (Arith Add IntT)
                          [App (Arith Mul IntT)
                             [Lit (IntLit 31);
                              App (Arith Add IntT)
                                [Lit (IntLit 1612); App Opapp [Var (Short «monadic_enc_hash_cmp»); Var (Short «v6»)]]];
                           Var (Short «v5»)]];
                     App Opapp [App Opapp [Var (Short «monadic_enc_hash_reg_imm»); Var (Short «v11»)]; Var (Short «v4»)]]];
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v3»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v11»)]]);
           (Pcon (SOME (Short «Call»)) [Pvar «v7»],
            App (Arith Add IntT)
              [Lit (IntLit 1643);
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v7»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v11»)]]);
           (Pcon (SOME (Short «Jumpreg»)) [Pvar «v8»],App (Arith Add IntT) [Lit (IntLit 1674); Var (Short «v8»)]);
           (Pcon (SOME (Short «Loc»)) [Pvar «v10»; Pvar «v9»],
            App (Arith Add IntT)
              [App (Arith Mul IntT) [Lit (IntLit 31); App (Arith Add IntT) [Lit (IntLit 1705); Var (Short «v10»)]];
               App (Arith (Mod RoundDown) IntT)
                 [Let (SOME «k») (Var (Short «v9»))
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                       (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))); Var (Short «v11»)]])])) -/
def monadic_enc_hash_asm_v : v :=
  Closure (merge_env from_labProg_env_13 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v1"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1550)),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "monadic_enc_hash_inst"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v2"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1581)),
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v2"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v11")))]]),
          (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 31)),
                            App (Arith ast.Add IntT)
                              [App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 31)),
                                    App (Arith ast.Add IntT)
                                      [Lit (IntLit (int_of_num 1612)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "monadic_enc_hash_cmp"))),
                                            Ident («namespace».Short (implode (lit "v6")))]]],
                                Ident («namespace».Short (implode (lit "v5")))]],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "monadic_enc_hash_reg_imm"))),
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v4")))]]],
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v3"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v11")))]]),
          (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v7"))],
            App (Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1643)),
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v7"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v11")))]]),
          (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v8"))],
            App (Arith ast.Add IntT) [Lit (IntLit (int_of_num 1674)), Ident («namespace».Short (implode (lit "v8")))]),
          (Pcon (some («namespace».Short (implode (lit "Loc"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 31)),
                    App (Arith ast.Add IntT)
                      [Lit (IntLit (int_of_num 1705)), Ident («namespace».Short (implode (lit "v10")))]],
                App (Arith (ast.Mod RoundDown) IntT)
                  [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v9"))))
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (App (Arith ast.Sub IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                        (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v11")))]])]))

/- HOL4: from_labProg_env_14 = write «monadic_enc_hash_asm» monadic_enc_hash_asm_v from_labProg_env_13 -/
def from_labProg_env_14 : sem_env v :=
  write (implode (lit "monadic_enc_hash_asm")) monadic_enc_hash_asm_v from_labProg_env_13

/- HOL4: from_labProg_env_15 = write_cons «Lab» (2,TypeStamp «Lab» 103 0) from_labProg_env_14 -/
def from_labProg_env_15 : sem_env v :=
  write_cons (implode (lit "Lab")) (2, TypeStamp (implode (lit "Lab")) 103 0) from_labProg_env_14

/- HOL4: from_labProg_env_16 =
  write_cons «Halt» (0,TypeStamp «Halt» 104 6)
    (write_cons «Install» (0,TypeStamp «Install» 104 5)
       (write_cons «Callffi» (1,TypeStamp «Callffi» 104 4)
          (write_cons «Locvalue» (2,TypeStamp «Locvalue» 104 3)
             (write_cons «Call_1» (1,TypeStamp «Call_1» 104 2)
                (write_cons «Jumpcmp_1» (4,TypeStamp «Jumpcmp_1» 104 1)
                   (write_cons «Jump_2» (1,TypeStamp «Jump_2» 104 0) from_labProg_env_15)))))) -/
def from_labProg_env_16 : sem_env v :=
  write_cons (implode (lit "Halt")) (0, TypeStamp (implode (lit "Halt")) 104 6)
    (write_cons (implode (lit "Install")) (0, TypeStamp (implode (lit "Install")) 104 5)
      (write_cons (implode (lit "Callffi")) (1, TypeStamp (implode (lit "Callffi")) 104 4)
        (write_cons (implode (lit "Locvalue")) (2, TypeStamp (implode (lit "Locvalue")) 104 3)
          (write_cons (implode (lit "Call_1")) (1, TypeStamp (implode (lit "Call_1")) 104 2)
            (write_cons (implode (lit "Jumpcmp_1")) (4, TypeStamp (implode (lit "Jumpcmp_1")) 104 1)
              (write_cons (implode (lit "Jump_2")) (1, TypeStamp (implode (lit "Jump_2")) 104 0)
                from_labProg_env_15))))))

/- HOL4: lab_to_target_lab_inst_v =
  Closure (merge_env from_labProg_env_16 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v10»
       (Mat (Var (Short «v10»))
          [(Pcon (SOME (Short «Jump_2»)) [Pvar «v1»],Con (SOME (Short «Jump_1»)) [Var (Short «v11»)]);
           (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»],
            Con (SOME (Short «Jumpcmp»)) [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v11»)]);
           (Pcon (SOME (Short «Call_1»)) [Pvar «v6»],Con (SOME (Short «Call»)) [Var (Short «v11»)]);
           (Pcon (SOME (Short «Locvalue»)) [Pvar «v8»; Pvar «v7»],
            Con (SOME (Short «Loc»)) [Var (Short «v8»); Var (Short «v11»)]);
           (Pcon (SOME (Short «Callffi»)) [Pvar «v9»],Con (SOME (Short «Jump_1»)) [Var (Short «v11»)]);
           (Pcon (SOME (Short «Install»)) [],Con (SOME (Short «Jump_1»)) [Var (Short «v11»)]);
           (Pcon (SOME (Short «Halt»)) [],Con (SOME (Short «Jump_1»)) [Var (Short «v11»)])])) -/
def lab_to_target_lab_inst_v : v :=
  Closure (merge_env from_labProg_env_16 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v10"))
      (Mat (Ident («namespace».Short (implode (lit "v10"))))
        [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Jump_1")))) [Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Jumpcmp"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v6"))],
            Con (some («namespace».Short (implode (lit "Call")))) [Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Con (some («namespace».Short (implode (lit "Loc"))))
              [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v9"))],
            Con (some («namespace».Short (implode (lit "Jump_1")))) [Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Install")))) [],
            Con (some («namespace».Short (implode (lit "Jump_1")))) [Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
            Con (some («namespace».Short (implode (lit "Jump_1"))))
              [Ident («namespace».Short (implode (lit "v11")))])]))

/- HOL4: from_labProg_env_17 = write «lab_to_target_lab_inst» lab_to_target_lab_inst_v from_labProg_env_16 -/
def from_labProg_env_17 : sem_env v :=
  write (implode (lit "lab_to_target_lab_inst")) lab_to_target_lab_inst_v from_labProg_env_16

/- HOL4: from_labProg_env_18 =
  write_cons «Sharemem» (3,TypeStamp «Sharemem» 105 1)
    (write_cons «Asmi» (1,TypeStamp «Asmi» 105 0) from_labProg_env_17) -/
def from_labProg_env_18 : sem_env v :=
  write_cons (implode (lit "Sharemem")) (3, TypeStamp (implode (lit "Sharemem")) 105 1)
    (write_cons (implode (lit "Asmi")) (1, TypeStamp (implode (lit "Asmi")) 105 0) from_labProg_env_17)

/- HOL4: lab_to_target_compile_shmem_v =
  Closure (merge_env from_labProg_env_18 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Asmi»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Sharemem»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
         Con (SOME (Short «Inst»)) [Con (SOME (Short «Mem»)) [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]])]) -/
def lab_to_target_compile_shmem_v : v :=
  Closure (merge_env from_labProg_env_18 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Asmi")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Sharemem"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Inst"))))
            [Con (some («namespace».Short (implode (lit "Mem"))))
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                  Ident («namespace».Short (implode (lit "v2")))]])])

/- HOL4: from_labProg_env_19 = write «lab_to_target_compile_shmem» lab_to_target_compile_shmem_v from_labProg_env_18 -/
def from_labProg_env_19 : sem_env v :=
  write (implode (lit "lab_to_target_compile_shmem")) lab_to_target_compile_shmem_v from_labProg_env_18

/- HOL4: from_labProg_env_20 =
  write_cons «Labasm» (4,TypeStamp «Labasm» 106 2)
    (write_cons «Asm» (3,TypeStamp «Asm» 106 1) (write_cons «Label» (3,TypeStamp «Label» 106 0) from_labProg_env_19)) -/
def from_labProg_env_20 : sem_env v :=
  write_cons (implode (lit "Labasm")) (4, TypeStamp (implode (lit "Labasm")) 106 2)
    (write_cons (implode (lit "Asm")) (3, TypeStamp (implode (lit "Asm")) 106 1)
      (write_cons (implode (lit "Label")) (3, TypeStamp (implode (lit "Label")) 106 0) from_labProg_env_19))

/- HOL4: from_labProg_env_21 = write_cons «Section» (3,TypeStamp «Section» 107 0) from_labProg_env_20 -/
def from_labProg_env_21 : sem_env v :=
  write_cons (implode (lit "Section")) (3, TypeStamp (implode (lit "Section")) 107 0) from_labProg_env_20

/- HOL4: from_labProg_env_22 =
  write_cons «Recordtypeienc_state_64» (1,TypeStamp «Recordtypeienc_state_64» 108 0) from_labProg_env_21 -/
def from_labProg_env_22 : sem_env v :=
  write_cons (implode (lit "Recordtypeienc_state_64")) (1, TypeStamp (implode (lit "Recordtypeienc_state_64")) 108 0)
    from_labProg_env_21

/- HOL4: monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v =
  Closure (merge_env from_labProg_env_22 (merge_env from_labProg_env init_env)) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypeienc_state_64»)) [Pvar «v1»],Var (Short «v1»))]) -/
def monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v : v :=
  Closure (merge_env from_labProg_env_22 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeienc_state_64")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_23 =
  write «monadic_enc64_recordtypeienc_state_64seldefhash_tab_64»
    monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v from_labProg_env_22 -/
def from_labProg_env_23 : sem_env v :=
  write (implode (lit "monadic_enc64_recordtypeienc_state_64seldefhash_tab_64"))
    monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_v from_labProg_env_22

/- HOL4: monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v =
  Closure (merge_env from_labProg_env_23 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypeienc_state_64»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypeienc_state_64»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v : v :=
  Closure (merge_env from_labProg_env_23 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeienc_state_64")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeienc_state_64"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_24 =
  write «monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd»
    monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v from_labProg_env_23 -/
def from_labProg_env_24 : sem_env v :=
  write (implode (lit "monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd"))
    monadic_enc64_recordtypeienc_state_64seldefhash_tab_64_fupd_v from_labProg_env_23

/- HOL4: from_labProg_env_25 =
  write_cons «Recordtypeenc_state_64» (1,TypeStamp «Recordtypeenc_state_64» 109 0) from_labProg_env_24 -/
def from_labProg_env_25 : sem_env v :=
  write_cons (implode (lit "Recordtypeenc_state_64")) (1, TypeStamp (implode (lit "Recordtypeenc_state_64")) 109 0)
    from_labProg_env_24

/- HOL4: monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v =
  Closure (merge_env from_labProg_env_25 (merge_env from_labProg_env init_env)) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypeenc_state_64»)) [Pvar «v1»],Var (Short «v1»))]) -/
def monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v : v :=
  Closure (merge_env from_labProg_env_25 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenc_state_64")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_26 =
  write «monadic_enc64_recordtypeenc_state_64seldefhash_tab_64» monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v
    from_labProg_env_25 -/
def from_labProg_env_26 : sem_env v :=
  write (implode (lit "monadic_enc64_recordtypeenc_state_64seldefhash_tab_64"))
    monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_v from_labProg_env_25

/- HOL4: monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v =
  Closure (merge_env from_labProg_env_26 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypeenc_state_64»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypeenc_state_64»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v : v :=
  Closure (merge_env from_labProg_env_26 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenc_state_64")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenc_state_64"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_27 =
  write «monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd»
    monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v from_labProg_env_26 -/
def from_labProg_env_27 : sem_env v :=
  write (implode (lit "monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd"))
    monadic_enc64_recordtypeenc_state_64seldefhash_tab_64_fupd_v from_labProg_env_26

/- HOL4: enc_secs_64_aux_v =
  Closure (merge_env from_labProg_env_27 (merge_env from_labProg_env init_env)) «v3_enc_»
    (Fun «v2_n_»
       (Fun «v1_xs_»
          (Let (SOME «hash_tab_64») (App Aalloc [Var (Short «v2_n_»); Con (SOME (Short «[]»)) []])
             (Let (SOME «monadic_enc64_lookup_ins_table_64»)
                (Fun «v7»
                   (Fun «v8»
                      (Fun «v6»
                         (Let (SOME «v5»)
                            (App (Arith (Mod RoundDown) IntT)
                               [App Opapp
                                  [App Opapp [Var (Short «monadic_enc_hash_asm»); Var (Short «v8»)]; Var (Short «v6»)];
                                Var (Short «v8»)])
                            (Let (SOME «v4») (App Asub [Var (Short «hash_tab_64»); Var (Short «v5»)])
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v4»)];
                                      Var (Short «v6»)])
                                  [(Pcon (SOME (Short «None»)) (MAP Pvar []),
                                    Let (SOME «v2») (App Opapp [Var (Short «v7»); Var (Short «v6»)])
                                      (Let (SOME «v1»)
                                         (App Aupdate
                                            [Var (Short «hash_tab_64»); Var (Short «v5»);
                                             Con (SOME (Short «::»))
                                               [Con NONE [Var (Short «v6»); Var (Short «v2»)]; Var (Short «v4»)]])
                                         (Var (Short «v2»))));
                                   (Pcon (SOME (Short «Some»)) (MAP Pvar [«v3»]),Var (Short «v3»))]))))))
                (Let (SOME «monadic_enc64_enc_line_hash_64»)
                   (Fun «v13»
                      (Fun «v16»
                         (Fun «v14»
                            (Fun «v15»
                               (Mat (Var (Short «v15»))
                                  [(Pcon (SOME (Short «Label»)) (MAP Pvar [«v3»; «v2»; «v1»]),
                                    Con (SOME (Short «Label»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v16»)]);
                                   (Pcon (SOME (Short «Asm»)) (MAP Pvar [«v7»; «v6»; «v5»]),
                                    Let (SOME «v4»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «monadic_enc64_lookup_ins_table_64»); Var (Short «v13»)];
                                             Var (Short «v14»)];
                                          App Opapp [Var (Short «lab_to_target_compile_shmem»); Var (Short «v7»)]])
                                      (Con (SOME (Short «Asm»))
                                         [Var (Short «v7»); Var (Short «v4»);
                                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]));
                                   (Pcon (SOME (Short «Labasm»)) (MAP Pvar [«v12»; «v11»; «v10»; «v9»]),
                                    Let (SOME «v8»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «monadic_enc64_lookup_ins_table_64»); Var (Short «v13»)];
                                             Var (Short «v14»)];
                                          App Opapp
                                            [App Opapp [Var (Short «lab_to_target_lab_inst»); Lit (IntLit 0)];
                                             Var (Short «v12»)]])
                                      (Con (SOME (Short «Labasm»))
                                         [Var (Short «v12»); Lit (IntLit 0); Var (Short «v8»);
                                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]]))])))))
                   (Letrec
                      [(«monadic_enc64_enc_line_hash_64_ls»,«v5»,
                        Fun «v8»
                          (Fun «v6»
                             (Fun «v7»
                                (Mat (Var (Short «v7»))
                                   [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con (SOME (Short «[]»)) []);
                                    (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
                                     Let (SOME «v2»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [Var (Short «monadic_enc64_enc_line_hash_64»); Var (Short «v5»)];
                                                 Var (Short «v8»)]; Var (Short «v6»)]; Var (Short «v4»)])
                                       (Let (SOME «v1»)
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «monadic_enc64_enc_line_hash_64_ls»);
                                                       Var (Short «v5»)]; Var (Short «v8»)]; Var (Short «v6»)];
                                              Var (Short «v3»)])
                                          (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])))]))))]
                      (Letrec
                         [(«monadic_enc64_enc_sec_hash_64_ls»,«v10»,
                           Fun «v9»
                             (Fun «v11»
                                (Fun «v8»
                                   (Mat (Var (Short «v8»))
                                      [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con (SOME (Short «[]»)) []);
                                       (Pcon (SOME (Short «::»)) (MAP Pvar [«v7»; «v6»]),
                                        Mat (Var (Short «v7»))
                                          [(Pcon (SOME (Short «Section»)) (MAP Pvar [«v5»; «v4»; «v3»]),
                                            Let (SOME «v2»)
                                              (App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «monadic_enc64_enc_line_hash_64_ls»);
                                                           Var (Short «v10»)]; Var (Short «v9»)]; Var (Short «v11»)];
                                                  Var (Short «v4»)])
                                              (Let (SOME «v1»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «monadic_enc64_enc_sec_hash_64_ls»);
                                                              Var (Short «v10»)]; Var (Short «v9»)]; Var (Short «v11»)];
                                                     Var (Short «v6»)])
                                                 (Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Section»))
                                                       [Var (Short «v5»); Var (Short «v2»); Var (Short «v3»)];
                                                     Var (Short «v1»)])))])]))))]
                         (Let (SOME «monadic_enc64_enc_sec_hash_64_ls_full»)
                            (Fun «v1»
                               (Fun «v2»
                                  (Fun «v3»
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «monadic_enc64_enc_sec_hash_64_ls»); Var (Short «v1»)];
                                               App Opapp
                                                 [Var (Long «List» (Short «length»));
                                                  App Opapp
                                                    [Var (Short «v1»);
                                                     Con (SOME (Short «Inst»)) [Con (SOME (Short «Skip»)) []]]]];
                                            Var (Short «v2»)]; Var (Short «v3»)]))))
                            (handle_all
                               (Con (SOME (Short «M_success»))
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [Var (Short «monadic_enc64_enc_sec_hash_64_ls_full»); Var (Short «v3_enc_»)];
                                         Var (Short «v2_n_»)]; Var (Short «v1_xs_»)]]) «M_failure»))))))))) -/
def enc_secs_64_aux_v : v :=
  Closure (merge_env from_labProg_env_27 (merge_env from_labProg_env init_env)) (implode (lit "v3_enc_"))
    (Fun (implode (lit "v2_n_"))
      (Fun (implode (lit "v1_xs_"))
        (Let (some (implode (lit "hash_tab_64")))
          (App Aalloc
            [Ident («namespace».Short (implode (lit "v2_n_"))), Con (some («namespace».Short (implode (lit "[]")))) []])
          (Let (some (implode (lit "monadic_enc64_lookup_ins_table_64")))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Fun (implode (lit "v6"))
                  (Let (some (implode (lit "v5")))
                    (App (Arith (ast.Mod RoundDown) IntT)
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "monadic_enc_hash_asm"))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v8")))])
                    (Let (some (implode (lit "v4")))
                      (App Asub
                        [Ident («namespace».Short (implode (lit "hash_tab_64"))),
                          Ident («namespace».Short (implode (lit "v5")))])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Alist"))
                                    («namespace».Short (implode (lit "lookup")))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v6")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) (MAP Pvar []),
                            Let (some (implode (lit "v2")))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6")))])
                              (Let (some (implode (lit "v1")))
                                (App Aupdate
                                  [Ident («namespace».Short (implode (lit "hash_tab_64"))),
                                    Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v4")))]])
                                (Ident («namespace».Short (implode (lit "v2")))))),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) (MAP Pvar [implode (lit "v3")]),
                            Ident («namespace».Short (implode (lit "v3"))))]))))))
            (Let (some (implode (lit "monadic_enc64_enc_line_hash_64")))
              (Fun (implode (lit "v13"))
                (Fun (implode (lit "v16"))
                  (Fun (implode (lit "v14"))
                    (Fun (implode (lit "v15"))
                      (Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon (some («namespace».Short (implode (lit "Label"))))
                              (MAP Pvar [implode (lit "v3"), implode (lit "v2"), implode (lit "v1")]),
                            Con (some («namespace».Short (implode (lit "Label"))))
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v16")))]),
                          (Pcon (some («namespace».Short (implode (lit "Asm"))))
                              (MAP Pvar [implode (lit "v7"), implode (lit "v6"), implode (lit "v5")]),
                            Let (some (implode (lit "v4")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "monadic_enc64_lookup_ins_table_64"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_compile_shmem"))),
                                      Ident («namespace».Short (implode (lit "v7")))]])
                              (Con (some («namespace».Short (implode (lit "Asm"))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v4"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v4")))]])),
                          (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                              (MAP Pvar
                                [implode (lit "v12"), implode (lit "v11"), implode (lit "v10"), implode (lit "v9")]),
                            Let (some (implode (lit "v8")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "monadic_enc64_lookup_ins_table_64"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_lab_inst"))),
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "v12")))]])
                              (Con (some («namespace».Short (implode (lit "Labasm"))))
                                [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0)),
                                  Ident («namespace».Short (implode (lit "v8"))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v8")))]]))])))))
              (Letrec
                [(implode (lit "monadic_enc64_enc_line_hash_64_ls"), implode (lit "v5"),
                    Fun (implode (lit "v8"))
                      (Fun (implode (lit "v6"))
                        (Fun (implode (lit "v7"))
                          (Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                Con (some («namespace».Short (implode (lit "[]")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  (MAP Pvar [implode (lit "v4"), implode (lit "v3")]),
                                Let (some (implode (lit "v2")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "monadic_enc64_enc_line_hash_64"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v4")))])
                                  (Let (some (implode (lit "v1")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "monadic_enc64_enc_line_hash_64_ls"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "v3")))])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v1")))])))]))))]
                (Letrec
                  [(implode (lit "monadic_enc64_enc_sec_hash_64_ls"), implode (lit "v10"),
                      Fun (implode (lit "v9"))
                        (Fun (implode (lit "v11"))
                          (Fun (implode (lit "v8"))
                            (Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) (MAP Pvar []),
                                  Con (some («namespace».Short (implode (lit "[]")))) []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    (MAP Pvar [implode (lit "v7"), implode (lit "v6")]),
                                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                                    [(Pcon (some («namespace».Short (implode (lit "Section"))))
                                          (MAP Pvar [implode (lit "v5"), implode (lit "v4"), implode (lit "v3")]),
                                        Let (some (implode (lit "v2")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "monadic_enc64_enc_line_hash_64_ls"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v9")))],
                                                  Ident («namespace».Short (implode (lit "v11")))],
                                              Ident («namespace».Short (implode (lit "v4")))])
                                          (Let (some (implode (lit "v1")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "monadic_enc64_enc_sec_hash_64_ls"))),
                                                            Ident («namespace».Short (implode (lit "v10")))],
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    Ident («namespace».Short (implode (lit "v11")))],
                                                Ident («namespace».Short (implode (lit "v6")))])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Section"))))
                                                  [Ident («namespace».Short (implode (lit "v5"))),
                                                    Ident («namespace».Short (implode (lit "v2"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v1")))])))])]))))]
                  (Let (some (implode (lit "monadic_enc64_enc_sec_hash_64_ls_full")))
                    (Fun (implode (lit "v1"))
                      (Fun (implode (lit "v2"))
                        (Fun (implode (lit "v3"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "monadic_enc64_enc_sec_hash_64_ls"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "v1"))),
                                              Con (some («namespace».Short (implode (lit "Inst"))))
                                                [Con (some («namespace».Short (implode (lit "Skip")))) []]]]],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v3")))]))))
                    (handle_all
                      (Con (some («namespace».Short (implode (lit "M_success"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "monadic_enc64_enc_sec_hash_64_ls_full"))),
                                      Ident («namespace».Short (implode (lit "v3_enc_")))],
                                  Ident («namespace».Short (implode (lit "v2_n_")))],
                              Ident («namespace».Short (implode (lit "v1_xs_")))]])
                      (implode (lit "M_failure")))))))))))

/- HOL4: from_labProg_env_28 = write «enc_secs_64_aux» enc_secs_64_aux_v from_labProg_env_27 -/
def from_labProg_env_28 : sem_env v :=
  write (implode (lit "enc_secs_64_aux")) enc_secs_64_aux_v from_labProg_env_27

/- HOL4: monadic_enc64_enc_secs_64_v =
  Closure (merge_env from_labProg_env_28 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «enc_secs_64_aux»); Var (Short «v3»)];
                    If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 1)) (Var (Short «v4»))];
                 Var (Short «v5»)])
             [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],Var (Short «v1»));
              (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],Con (SOME (Short «[]»)) [])]))) -/
def monadic_enc64_enc_secs_64_v : v :=
  Closure (merge_env from_labProg_env_28 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "enc_secs_64_aux"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 1))) (Ident («namespace».Short (implode (lit "v4"))))],
              Ident («namespace».Short (implode (lit "v5")))])
          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1")))),
            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "[]")))) [])])))

/- HOL4: from_labProg_env_29 = write «monadic_enc64_enc_secs_64» monadic_enc64_enc_secs_64_v from_labProg_env_28 -/
def from_labProg_env_29 : sem_env v :=
  write (implode (lit "monadic_enc64_enc_secs_64")) monadic_enc64_enc_secs_64_v from_labProg_env_28

/- HOL4: lab_filter_not_skip_v =
  Closure (merge_env from_labProg_env_29 (merge_env from_labProg_env init_env)) «v32»
    (Mat (Var (Short «v32»))
       [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Asm»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Mat (Var (Short «v27»))
           [(Pcon (SOME (Short «Asmi»)) [Pvar «v21»],
             Mat (Var (Short «v21»))
               [(Pcon (SOME (Short «Inst»)) [Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Skip»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Const_1»)) [Pvar «v5»; Pvar «v4»],
                     App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Arith»)) [Pvar «v6»],
                     App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Mem»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                     App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Fp»)) [Pvar «v10»],
                     App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                (Pcon (SOME (Short «Jump_1»)) [Pvar «v12»],
                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Call»)) [Pvar «v17»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Jumpreg»)) [Pvar «v18»],
                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Loc»)) [Pvar «v20»; Pvar «v19»],
                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
            (Pcon (SOME (Short «Sharemem»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Short «Labasm»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def lab_filter_not_skip_v : v :=
  Closure (merge_env from_labProg_env_29 (merge_env from_labProg_env init_env)) (implode (lit "v32"))
    (Mat (Ident («namespace».Short (implode (lit "v32"))))
      [(Pcon (some («namespace».Short (implode (lit "Label"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Asm"))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          Mat (Ident («namespace».Short (implode (lit "v27"))))
            [(Pcon (some («namespace».Short (implode (lit "Asmi")))) [Pvar (implode (lit "v21"))],
                Mat (Ident («namespace».Short (implode (lit "v21"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v6"))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "Mem"))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v10"))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                    (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v12"))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                          Pvar (implode (lit "v13"))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v17"))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v18"))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Loc"))))
                        [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
              (Pcon (some («namespace».Short (implode (lit "Sharemem"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Short (implode (lit "Labasm"))))
            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29")),
              Pvar (implode (lit "v28"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_labProg_env_30 = write «lab_filter_not_skip» lab_filter_not_skip_v from_labProg_env_29 -/
def from_labProg_env_30 : sem_env v :=
  write (implode (lit "lab_filter_not_skip")) lab_filter_not_skip_v from_labProg_env_29

/- HOL4: lab_filter_filter_skip_v =
  Recclosure (merge_env from_labProg_env_30 (merge_env from_labProg_env init_env))
    [(«lab_filter_filter_skip»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v5»))
            [(Pcon (SOME (Short «Section»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con (SOME (Short «Section»))
                   [Var (Short «v3»);
                    App Opapp
                      [App Opapp [Var (Long «List» (Short «filter»)); Var (Short «lab_filter_not_skip»)];
                       Var (Short «v2»)]; Var (Short «v1»)];
                 App Opapp [Var (Short «lab_filter_filter_skip»); Var (Short «v4»)]])])])] «lab_filter_filter_skip» -/
def lab_filter_filter_skip_v : v :=
  Recclosure (merge_env from_labProg_env_30 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_filter_filter_skip"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "Section"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Section"))))
                          [Ident («namespace».Short (implode (lit "v3"))),
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "filter")))),
                                    Ident («namespace».Short (implode (lit "lab_filter_not_skip")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "lab_filter_filter_skip"))),
                            Ident («namespace».Short (implode (lit "v4")))]])])])]
    (implode (lit "lab_filter_filter_skip"))

/- HOL4: from_labProg_env_31 = write «lab_filter_filter_skip» lab_filter_filter_skip_v from_labProg_env_30 -/
def from_labProg_env_31 : sem_env v :=
  write (implode (lit "lab_filter_filter_skip")) lab_filter_filter_skip_v from_labProg_env_30

/- HOL4: from_labProg_env_32 =
  write_cons «Mappedwrite» (0,TypeStamp «Mappedwrite» 110 1)
    (write_cons «Mappedread» (0,TypeStamp «Mappedread» 110 0) from_labProg_env_31) -/
def from_labProg_env_32 : sem_env v :=
  write_cons (implode (lit "Mappedwrite")) (0, TypeStamp (implode (lit "Mappedwrite")) 110 1)
    (write_cons (implode (lit "Mappedread")) (0, TypeStamp (implode (lit "Mappedread")) 110 0) from_labProg_env_31)

/- HOL4: from_labProg_env_33 =
  write_cons «Sharedmem» (1,TypeStamp «Sharedmem» 111 1)
    (write_cons «Extcall» (1,TypeStamp «Extcall» 111 0) from_labProg_env_32) -/
def from_labProg_env_33 : sem_env v :=
  write_cons (implode (lit "Sharedmem")) (1, TypeStamp (implode (lit "Sharedmem")) 111 1)
    (write_cons (implode (lit "Extcall")) (1, TypeStamp (implode (lit "Extcall")) 111 0) from_labProg_env_32)

/- HOL4: lab_to_target_find_pos_v =
  Closure (merge_env from_labProg_env_33 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Lab»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v1»)];
                  App Opapp
                    [App Opapp [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v2»)]; Var (Short «v3»)];
                     Con (SOME (Short «Ln»)) []]]; Lit (IntLit 0)])])) -/
def lab_to_target_find_pos_v : v :=
  Closure (merge_env from_labProg_env_33 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Lab")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con (some («namespace».Short (implode (lit "Ln")))) []]],
                Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_labProg_env_34 = write «lab_to_target_find_pos» lab_to_target_find_pos_v from_labProg_env_33 -/
def from_labProg_env_34 : sem_env v :=
  write (implode (lit "lab_to_target_find_pos")) lab_to_target_find_pos_v from_labProg_env_33

/- HOL4: lab_to_target_get_label_v =
  Closure (merge_env from_labProg_env_34 (merge_env from_labProg_env init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Jump_2»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»],Var (Short «v2»));
        (Pcon (SOME (Short «Call_1»)) [Pvar «v6»],Var (Short «v6»));
        (Pcon (SOME (Short «Locvalue»)) [Pvar «v8»; Pvar «v7»],Var (Short «v7»));
        (Pcon (SOME (Short «Callffi»)) [Pvar «v9»],Con (SOME (Short «Lab»)) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Install»)) [],Con (SOME (Short «Lab»)) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Halt»)) [],Con (SOME (Short «Lab»)) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def lab_to_target_get_label_v : v :=
  Closure (merge_env from_labProg_env_34 (merge_env from_labProg_env init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v2")))),
        (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v6"))],
          Ident («namespace».Short (implode (lit "v6")))),
        (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Ident («namespace».Short (implode (lit "v7")))),
        (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "Lab"))))
            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Install")))) [],
          Con (some («namespace».Short (implode (lit "Lab"))))
            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
          Con (some («namespace».Short (implode (lit "Lab"))))
            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_labProg_env_35 = write «lab_to_target_get_label» lab_to_target_get_label_v from_labProg_env_34 -/
def from_labProg_env_35 : sem_env v :=
  write (implode (lit "lab_to_target_get_label")) lab_to_target_get_label_v from_labProg_env_34

/- HOL4: misc_find_index_v =
  Recclosure (merge_env from_labProg_env_35 (merge_env from_labProg_env init_env))
    [(«misc_find_index»,«v6»,
      Fun «v5»
        (Fun «v7»
           (Mat (Con NONE [Var (Short «v5»); Var (Short «v7»)])
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    If (App Equality [Var (Short «v2»); Var (Short «v6»)])
                      (Con (SOME (Short «Some»)) [Var (Short «v3»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «misc_find_index»); Var (Short «v6»)]; Var (Short «v1»)];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))])])))] «misc_find_index» -/
def misc_find_index_v : v :=
  Recclosure (merge_env from_labProg_env_35 (merge_env from_labProg_env init_env))
    [(implode (lit "misc_find_index"), implode (lit "v6"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v7"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v7")))])
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v6")))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "v3")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "misc_find_index"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]]))])])))]
    (implode (lit "misc_find_index"))

/- HOL4: from_labProg_env_36 = write «misc_find_index» misc_find_index_v from_labProg_env_35 -/
def from_labProg_env_36 : sem_env v :=
  write (implode (lit "misc_find_index")) misc_find_index_v from_labProg_env_35

/- HOL4: lab_to_target_get_ffi_index_v =
  Closure (merge_env from_labProg_env_36 (merge_env from_labProg_env init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [Var (Short «misc_the»); Lit (IntLit 0)];
           App Opapp
             [App Opapp [App Opapp [Var (Short «misc_find_index»); Var (Short «v2»)]; Var (Short «v1»)]; Lit (IntLit 0)]])) -/
def lab_to_target_get_ffi_index_v : v :=
  Closure (merge_env from_labProg_env_36 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "misc_the"))), Lit (IntLit (int_of_num 0))],
          App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "misc_find_index"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))],
              Lit (IntLit (int_of_num 0))]]))

/- HOL4: from_labProg_env_37 = write «lab_to_target_get_ffi_index» lab_to_target_get_ffi_index_v from_labProg_env_36 -/
def from_labProg_env_37 : sem_env v :=
  write (implode (lit "lab_to_target_get_ffi_index")) lab_to_target_get_ffi_index_v from_labProg_env_36

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def lab_to_target_ffi_offset_v : v := (HOL.Aux.specPick fun x => NUM ffi_offset x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_labProg_env_37 (merge_env from_labProg_env init_env))
          (Lit (IntLit (int_of_num 16))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 16))) → refs' = [])).val

/- HOL4: from_labProg_env_38 = write «lab_to_target_ffi_offset» lab_to_target_ffi_offset_v from_labProg_env_37 -/
def from_labProg_env_38 : sem_env v :=
  write (implode (lit "lab_to_target_ffi_offset")) lab_to_target_ffi_offset_v from_labProg_env_37

/- HOL4: lab_to_target_get_jump_offset_v =
  Closure (merge_env from_labProg_env_38 (merge_env from_labProg_env init_env)) «v10»
    (Fun «v11»
       (Fun «v12»
          (Fun «v13»
             (Mat (Var (Short «v10»))
                [(Pcon (SOME (Short «Jump_2»)) [Pvar «v1»],
                  App (Arith Sub IntT)
                    [App Opapp
                       [App Opapp
                          [Var (Short «lab_to_target_find_pos»);
                           App Opapp
                             [Var (Short «lab_to_target_get_label»); Con (SOME (Short «Jump_2»)) [Var (Short «v1»)]]];
                        Var (Short «v12»)]; Var (Short «v13»)]);
                 (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»],
                  App (Arith Sub IntT)
                    [App Opapp
                       [App Opapp
                          [Var (Short «lab_to_target_find_pos»);
                           App Opapp
                             [Var (Short «lab_to_target_get_label»);
                              Con (SOME (Short «Jumpcmp_1»))
                                [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]]];
                        Var (Short «v12»)]; Var (Short «v13»)]);
                 (Pcon (SOME (Short «Call_1»)) [Pvar «v6»],
                  App (Arith Sub IntT)
                    [App Opapp
                       [App Opapp
                          [Var (Short «lab_to_target_find_pos»);
                           App Opapp
                             [Var (Short «lab_to_target_get_label»); Con (SOME (Short «Call_1»)) [Var (Short «v6»)]]];
                        Var (Short «v12»)]; Var (Short «v13»)]);
                 (Pcon (SOME (Short «Locvalue»)) [Pvar «v8»; Pvar «v7»],
                  App (Arith Sub IntT)
                    [App Opapp
                       [App Opapp
                          [Var (Short «lab_to_target_find_pos»);
                           App Opapp
                             [Var (Short «lab_to_target_get_label»);
                              Con (SOME (Short «Locvalue»)) [Var (Short «v8»); Var (Short «v7»)]]]; Var (Short «v12»)];
                     Var (Short «v13»)]);
                 (Pcon (SOME (Short «Callffi»)) [Pvar «v9»],
                  App (Arith Sub IntT)
                    [Lit (IntLit 0);
                     App (Arith Add IntT)
                       [Var (Short «v13»);
                        App (Arith Mul IntT)
                          [App (Arith Add IntT)
                             [Lit (IntLit 3);
                              App Opapp
                                [App Opapp [Var (Short «lab_to_target_get_ffi_index»); Var (Short «v11»)];
                                 Con (SOME (Short «Extcall»)) [Var (Short «v9»)]]];
                           Var (Short «lab_to_target_ffi_offset»)]]]);
                 (Pcon (SOME (Short «Install»)) [],
                  App (Arith Sub IntT)
                    [Lit (IntLit 0);
                     App (Arith Add IntT)
                       [Var (Short «v13»);
                        App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «lab_to_target_ffi_offset»)]]]);
                 (Pcon (SOME (Short «Halt»)) [],
                  App (Arith Sub IntT)
                    [Lit (IntLit 0); App (Arith Add IntT) [Var (Short «v13»); Var (Short «lab_to_target_ffi_offset»)]])])))) -/
def lab_to_target_get_jump_offset_v : v :=
  Closure (merge_env from_labProg_env_38 (merge_env from_labProg_env init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v12"))
        (Fun (implode (lit "v13"))
          (Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v1"))],
                App (Arith ast.Sub IntT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "lab_to_target_find_pos"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "lab_to_target_get_label"))),
                                Con (some («namespace».Short (implode (lit "Jump_2"))))
                                  [Ident («namespace».Short (implode (lit "v1")))]]],
                        Ident («namespace».Short (implode (lit "v12")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                    Pvar (implode (lit "v2"))],
                App (Arith ast.Sub IntT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "lab_to_target_find_pos"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "lab_to_target_get_label"))),
                                Con (some («namespace».Short (implode (lit "Jumpcmp_1"))))
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]],
                        Ident («namespace».Short (implode (lit "v12")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v6"))],
                App (Arith ast.Sub IntT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "lab_to_target_find_pos"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "lab_to_target_get_label"))),
                                Con (some («namespace».Short (implode (lit "Call_1"))))
                                  [Ident («namespace».Short (implode (lit "v6")))]]],
                        Ident («namespace».Short (implode (lit "v12")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                App (Arith ast.Sub IntT)
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "lab_to_target_find_pos"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "lab_to_target_get_label"))),
                                Con (some («namespace».Short (implode (lit "Locvalue"))))
                                  [Ident («namespace».Short (implode (lit "v8"))),
                                    Ident («namespace».Short (implode (lit "v7")))]]],
                        Ident («namespace».Short (implode (lit "v12")))],
                    Ident («namespace».Short (implode (lit "v13")))]),
              (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v9"))],
                App (Arith ast.Sub IntT)
                  [Lit (IntLit (int_of_num 0)),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v13"))),
                        App (Arith ast.Mul IntT)
                          [App (Arith ast.Add IntT)
                              [Lit (IntLit (int_of_num 3)),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "lab_to_target_get_ffi_index"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Con (some («namespace».Short (implode (lit "Extcall"))))
                                      [Ident («namespace».Short (implode (lit "v9")))]]],
                            Ident («namespace».Short (implode (lit "lab_to_target_ffi_offset")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Install")))) [],
                App (Arith ast.Sub IntT)
                  [Lit (IntLit (int_of_num 0)),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v13"))),
                        App (Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 2)),
                            Ident («namespace».Short (implode (lit "lab_to_target_ffi_offset")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
                App (Arith ast.Sub IntT)
                  [Lit (IntLit (int_of_num 0)),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v13"))),
                        Ident («namespace».Short (implode (lit "lab_to_target_ffi_offset")))]])]))))

/- HOL4: from_labProg_env_39 = write «lab_to_target_get_jump_offset» lab_to_target_get_jump_offset_v from_labProg_env_38 -/
def from_labProg_env_39 : sem_env v :=
  write (implode (lit "lab_to_target_get_jump_offset")) lab_to_target_get_jump_offset_v from_labProg_env_38

/- HOL4: asm_reg_ok_v =
  Closure (merge_env from_labProg_env_39 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v1»
       (Log Andalso
          (App (Test (Compare Lt) IntT)
             [Var (Short «v2»); App Opapp [Var (Short «recordtypeasm_configseldefreg_count»); Var (Short «v1»)]])
          (App (Arith Not BoolT)
             [App Opapp
                [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                 App Opapp [Var (Short «recordtypeasm_configseldefavoid_regs»); Var (Short «v1»)]]]))) -/
def asm_reg_ok_v : v :=
  Closure (merge_env from_labProg_env_39 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Log Andalso
        (App (Test (Compare Lt) IntT)
          [Ident («namespace».Short (implode (lit "v2"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefreg_count"))),
                Ident («namespace».Short (implode (lit "v1")))]])
        (App (Arith ast.Not BoolT)
          [App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefavoid_regs"))),
                    Ident («namespace».Short (implode (lit "v1")))]]])))

/- HOL4: from_labProg_env_40 = write «asm_reg_ok» asm_reg_ok_v from_labProg_env_39 -/
def from_labProg_env_40 : sem_env v := write (implode (lit "asm_reg_ok")) asm_reg_ok_v from_labProg_env_39

/- HOL4: asm_reg_imm_ok_v =
  Closure (merge_env from_labProg_env_40 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
               App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v1»)]; Var (Short «v4»)]);
              (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],
               Log Orelse
                 (Log Andalso (App Equality [Var (Short «v3»); Con (SOME (Short «Inl»)) [Con (SOME (Short «Xor»)) []]])
                    (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit (-1))]))
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «recordtypeasm_configseldefvalid_imm»); Var (Short «v4»)];
                        Var (Short «v3»)]; Var (Short «v2»)]))]))) -/
def asm_reg_imm_ok_v : v :=
  Closure (merge_env from_labProg_env_40 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v4")))]),
            (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
              Log Orelse
                (Log Andalso
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con (some («namespace».Short (implode (lit "Inl"))))
                        [Con (some («namespace».Short (implode (lit "Xor")))) []]])
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (-int_of_num 1))]))
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefvalid_imm"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]))])))

/- HOL4: from_labProg_env_41 = write «asm_reg_imm_ok» asm_reg_imm_ok_v from_labProg_env_40 -/
def from_labProg_env_41 : sem_env v :=
  write (implode (lit "asm_reg_imm_ok")) asm_reg_imm_ok_v from_labProg_env_40

/- HOL4: asm_arch_wordsize_v =
  Closure (merge_env from_labProg_env_41 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Armv7»)) [],Con (SOME (Short «Arch32»)) []);
        (Pcon (SOME (Short «Armv8»)) [],Con (SOME (Short «Arch64»)) []);
        (Pcon (SOME (Short «Mips»)) [],Con (SOME (Short «Arch64»)) []);
        (Pcon (SOME (Short «Risc_v»)) [],Con (SOME (Short «Arch64»)) []);
        (Pcon (SOME (Short «Ag32»)) [],Con (SOME (Short «Arch32»)) []);
        (Pcon (SOME (Short «X86_64»)) [],Con (SOME (Short «Arch64»)) [])]) -/
def asm_arch_wordsize_v : v :=
  Closure (merge_env from_labProg_env_41 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Armv7")))) [],
          Con (some («namespace».Short (implode (lit "Arch32")))) []),
        (Pcon (some («namespace».Short (implode (lit "Armv8")))) [],
          Con (some («namespace».Short (implode (lit "Arch64")))) []),
        (Pcon (some («namespace».Short (implode (lit "Mips")))) [],
          Con (some («namespace».Short (implode (lit "Arch64")))) []),
        (Pcon (some («namespace».Short (implode (lit "Risc_v")))) [],
          Con (some («namespace».Short (implode (lit "Arch64")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ag32")))) [],
          Con (some («namespace».Short (implode (lit "Arch32")))) []),
        (Pcon (some («namespace».Short (implode (lit "X86_64")))) [],
          Con (some («namespace».Short (implode (lit "Arch64")))) [])])

/- HOL4: from_labProg_env_42 = write «asm_arch_wordsize» asm_arch_wordsize_v from_labProg_env_41 -/
def from_labProg_env_42 : sem_env v :=
  write (implode (lit "asm_arch_wordsize")) asm_arch_wordsize_v from_labProg_env_41

/- HOL4: asm_arith_ok_v =
  Closure (merge_env from_labProg_env_42 (merge_env from_labProg_env init_env)) «v43»
    (Fun «v44»
       (Mat (Var (Short «v43»))
          [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                       (Log Orelse (App (Test Equal IntT) [Var (Short «v3»); Var (Short «v2»)])
                          (Log Andalso (App Equality [Var (Short «v4»); Con (SOME (Short «Or»)) []])
                             (App Equality [Var (Short «v1»); Con (SOME (Short «Reg_1»)) [Var (Short «v2»)]])))
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v3»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v2»)]; Var (Short «v44»)]))
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «asm_reg_imm_ok»); Con (SOME (Short «Inl»)) [Var (Short «v4»)]];
                     Var (Short «v1»)]; Var (Short «v44»)]));
           (Pcon (SOME (Short «Shift_1»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                       (App (Test Equal IntT) [Var (Short «v9»); Var (Short «v8»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v9»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v8»)]; Var (Short «v44»)]))
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «Reg_1»)) [Pvar «v5»],
                   Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v5»)]; Var (Short «v44»)])
                     (If
                        (App Equality
                           [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                            Con (SOME (Short «X86_64»)) []]) (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 1)])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
                  (Pcon (SOME (Short «Imm_1»)) [Pvar «v6»],
                   Log Andalso
                     (Log Andalso
                        (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)])
                           (App Equality [Var (Short «v10»); Con (SOME (Long «Ast» (Short «Lsl»))) []])
                           (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                        (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Var (Short «v6»)]))
                     (App (Test (Compare Lt) IntT)
                        [Var (Short «v6»);
                         App Opapp
                           [Var (Short «asm_arch_width_bits»);
                            App Opapp
                              [Var (Short «asm_arch_wordsize»);
                               App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)]]]]))]));
           (Pcon (SOME (Short «Div_1»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
            Log Andalso
              (Log Andalso
                 (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v13»)]; Var (Short «v44»)])
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v12»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v11»)]; Var (Short «v44»)]))
              (Log Orelse
                 (App Equality
                    [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                     Con (SOME (Short «Armv8»)) []])
                 (Log Orelse
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Mips»)) []])
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Risc_v»)) []]))));
           (Pcon (SOME (Short «Longmul»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (Log Andalso
                             (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v17»)]; Var (Short «v44»)])
                             (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v16»)]; Var (Short «v44»)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v15»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v14»)]; Var (Short «v44»)]))
                    (If
                       (App Equality
                          [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                           Con (SOME (Short «X86_64»)) []])
                       (Log Andalso
                          (Log Andalso (App (Test Equal IntT) [Var (Short «v17»); Lit (IntLit 2)])
                             (App (Test Equal IntT) [Var (Short «v16»); Lit (IntLit 0)]))
                          (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]))
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
                 (If
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Armv7»)) []])
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v17»); Var (Short «v16»)]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
              (If
                 (Log Orelse
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Armv8»)) []])
                    (Log Orelse
                       (App Equality
                          [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                           Con (SOME (Short «Risc_v»)) []])
                       (App Equality
                          [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                           Con (SOME (Short «Ag32»)) []])))
                 (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v17»); Var (Short «v15»)]])
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v17»); Var (Short «v14»)]]))
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
           (Pcon (SOME (Short «Longdiv»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (App Equality
                             [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                              Con (SOME (Short «X86_64»)) []])
                          (App (Test Equal IntT) [Var (Short «v22»); Lit (IntLit 0)]))
                       (App (Test Equal IntT) [Var (Short «v21»); Lit (IntLit 2)]))
                    (App (Test Equal IntT) [Var (Short «v20»); Lit (IntLit 2)]))
                 (App (Test Equal IntT) [Var (Short «v19»); Lit (IntLit 0)]))
              (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v18»)]; Var (Short «v44»)]));
           (Pcon (SOME (Short «Addcarry»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                             (App (Test Equal IntT) [Var (Short «v26»); Var (Short «v25»)])
                             (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v26»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v25»)]; Var (Short «v44»)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v24»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v23»)]; Var (Short «v44»)]))
              (If
                 (Log Orelse
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Mips»)) []])
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Risc_v»)) []]))
                 (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v26»); Var (Short «v24»)]])
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v26»); Var (Short «v23»)]]))
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
           (Pcon (SOME (Short «Addoverflow»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                             (App (Test Equal IntT) [Var (Short «v30»); Var (Short «v29»)])
                             (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v30»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v29»)]; Var (Short «v44»)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v28»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v27»)]; Var (Short «v44»)]))
              (If
                 (Log Orelse
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Mips»)) []])
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Risc_v»)) []]))
                 (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v30»); Var (Short «v28»)]])
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
           (Pcon (SOME (Short «Suboverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                             (App (Test Equal IntT) [Var (Short «v34»); Var (Short «v33»)])
                             (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v34»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v33»)]; Var (Short «v44»)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v32»)]; Var (Short «v44»)]))
                 (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v31»)]; Var (Short «v44»)]))
              (If
                 (Log Orelse
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Mips»)) []])
                    (App Equality
                       [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                        Con (SOME (Short «Risc_v»)) []]))
                 (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v34»); Var (Short «v32»)]])
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
           (Pcon (SOME (Short «Imul»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (Log Andalso
                             (Log Orelse
                                (App Equality
                                   [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                    Con (SOME (Short «X86_64»)) []])
                                (Log Orelse
                                   (App Equality
                                      [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                       Con (SOME (Short «Armv7»)) []])
                                   (Log Orelse
                                      (App Equality
                                         [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                          Con (SOME (Short «Armv8»)) []])
                                      (Log Orelse
                                         (App Equality
                                            [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                             Con (SOME (Short «Mips»)) []])
                                         (App Equality
                                            [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                             Con (SOME (Short «Risc_v»)) []])))))
                             (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v38»)]; Var (Short «v44»)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v37»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v36»)]; Var (Short «v44»)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v35»)]; Var (Short «v44»)]))
                 (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v38»); Var (Short «v35»)]]))
              (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v44»)])
                 (App (Test Equal IntT) [Var (Short «v38»); Var (Short «v37»)])
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])));
           (Pcon (SOME (Short «Idiv»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso
                          (Log Andalso
                             (Log Orelse
                                (App Equality
                                   [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                    Con (SOME (Short «X86_64»)) []])
                                (Log Orelse
                                   (App Equality
                                      [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                       Con (SOME (Short «Armv8»)) []])
                                   (Log Orelse
                                      (App Equality
                                         [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                          Con (SOME (Short «Mips»)) []])
                                      (App Equality
                                         [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                                          Con (SOME (Short «Risc_v»)) []]))))
                             (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v42»)]; Var (Short «v44»)]))
                          (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v41»)]; Var (Short «v44»)]))
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v40»)]; Var (Short «v44»)]))
                    (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v39»)]; Var (Short «v44»)]))
                 (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v42»); Var (Short «v41»)]]))
              (If
                 (App Equality
                    [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v44»)];
                     Con (SOME (Short «X86_64»)) []])
                 (Log Andalso
                    (Log Andalso
                       (Log Andalso (App (Test Equal IntT) [Var (Short «v42»); Lit (IntLit 0)])
                          (App (Test Equal IntT) [Var (Short «v41»); Lit (IntLit 2)]))
                       (App (Test Equal IntT) [Var (Short «v40»); Lit (IntLit 0)]))
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v39»); Lit (IntLit 2)]]))
                 (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))])) -/
def asm_arith_ok_v : v :=
  Closure (merge_env from_labProg_env_42 (merge_env from_labProg_env init_env)) (implode (lit "v43"))
    (Fun (implode (lit "v44"))
      (Mat (Ident («namespace».Short (implode (lit "v43"))))
        [(Pcon (some («namespace».Short (implode (lit "Binop"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v44")))])
                    (Log Orelse
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Log Andalso
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Con (some («namespace».Short (implode (lit "Or")))) []])
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con (some («namespace».Short (implode (lit "Reg_1"))))
                              [Ident («namespace».Short (implode (lit "v2")))]])))
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_imm_ok"))),
                          Con (some («namespace».Short (implode (lit "Inl"))))
                            [Ident («namespace».Short (implode (lit "v4")))]],
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v44")))])),
          (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v44")))])
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v5"))],
                    Log Andalso
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v44")))])
                      (If
                        (App Equality
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                Ident («namespace».Short (implode (lit "v44")))],
                            Con (some («namespace».Short (implode (lit "X86_64")))) []])
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 1))])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
                  (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v6"))],
                    Log Andalso
                      (Log Andalso
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl")))))
                                []])
                          (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                        (App (Test (Compare Leq) IntT)
                          [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v6")))]))
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v6"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "asm_arch_width_bits"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "asm_arch_wordsize"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v44")))]]]]))])),
          (Pcon (some («namespace».Short (implode (lit "Div_1"))))
              [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v44")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v12")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (Log Orelse
                (App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Con (some («namespace».Short (implode (lit "Armv8")))) []])
                (Log Orelse
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Mips")))) []])
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Risc_v")))) []])))),
          (Pcon (some («namespace».Short (implode (lit "Longmul"))))
              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                Pvar (implode (lit "v14"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (Log Andalso
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                                Ident («namespace».Short (implode (lit "v17")))],
                            Ident («namespace».Short (implode (lit "v44")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v44")))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v15")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (If
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                            Ident («namespace».Short (implode (lit "v44")))],
                        Con (some («namespace».Short (implode (lit "X86_64")))) []])
                    (Log Andalso
                      (Log Andalso
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v17"))), Lit (IntLit (int_of_num 2))])
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 0))]))
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))]))
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
                (If
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Armv7")))) []])
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v16")))]])
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
              (If
                (Log Orelse
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Armv8")))) []])
                  (Log Orelse
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                            Ident («namespace».Short (implode (lit "v44")))],
                        Con (some («namespace».Short (implode (lit "Risc_v")))) []])
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                            Ident («namespace».Short (implode (lit "v44")))],
                        Con (some («namespace».Short (implode (lit "Ag32")))) []])))
                (Log Andalso
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v15")))]])
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v14")))]]))
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
          (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (App Equality
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                              Ident («namespace».Short (implode (lit "v44")))],
                          Con (some («namespace».Short (implode (lit "X86_64")))) []])
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 0))]))
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v21"))), Lit (IntLit (int_of_num 2))]))
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 2))]))
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v19"))), Lit (IntLit (int_of_num 0))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v18")))],
                  Ident («namespace».Short (implode (lit "v44")))])),
          (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                Pvar (implode (lit "v23"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                            Ident («namespace».Short (implode (lit "v44")))])
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v26"))),
                            Ident («namespace».Short (implode (lit "v25")))])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v26")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v25")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v23")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (If
                (Log Orelse
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Mips")))) []])
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Risc_v")))) []]))
                (Log Andalso
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v26"))),
                          Ident («namespace».Short (implode (lit "v24")))]])
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v26"))),
                          Ident («namespace».Short (implode (lit "v23")))]]))
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
          (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                Pvar (implode (lit "v27"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                            Ident («namespace».Short (implode (lit "v44")))])
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v30"))),
                            Ident («namespace».Short (implode (lit "v29")))])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v30")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v29")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v28")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v27")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (If
                (Log Orelse
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Mips")))) []])
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Risc_v")))) []]))
                (App (Arith ast.Not BoolT)
                  [App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v30"))),
                        Ident («namespace».Short (implode (lit "v28")))]])
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
          (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
              [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                Pvar (implode (lit "v31"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                            Ident («namespace».Short (implode (lit "v44")))])
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v34"))),
                            Ident («namespace».Short (implode (lit "v33")))])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v34")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v33")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v32")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v31")))],
                    Ident («namespace».Short (implode (lit "v44")))]))
              (If
                (Log Orelse
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Mips")))) []])
                  (App Equality
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                          Ident («namespace».Short (implode (lit "v44")))],
                      Con (some («namespace».Short (implode (lit "Risc_v")))) []]))
                (App (Arith ast.Not BoolT)
                  [App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v34"))),
                        Ident («namespace».Short (implode (lit "v32")))]])
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
          (Pcon (some («namespace».Short (implode (lit "Imul"))))
              [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                Pvar (implode (lit "v35"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (Log Andalso
                        (Log Orelse
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                  Ident («namespace».Short (implode (lit "v44")))],
                              Con (some («namespace».Short (implode (lit "X86_64")))) []])
                          (Log Orelse
                            (App Equality
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                    Ident («namespace».Short (implode (lit "v44")))],
                                Con (some («namespace».Short (implode (lit "Armv7")))) []])
                            (Log Orelse
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Con (some («namespace».Short (implode (lit "Armv8")))) []])
                              (Log Orelse
                                (App Equality
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                        Ident («namespace».Short (implode (lit "v44")))],
                                    Con (some («namespace».Short (implode (lit "Mips")))) []])
                                (App Equality
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                        Ident («namespace».Short (implode (lit "v44")))],
                                    Con (some («namespace».Short (implode (lit "Risc_v")))) []])))))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                                Ident («namespace».Short (implode (lit "v38")))],
                            Ident («namespace».Short (implode (lit "v44")))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v37")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v36")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App (Arith ast.Not BoolT)
                  [App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Ident («namespace».Short (implode (lit "v35")))]]))
              (If
                (App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                    Ident («namespace».Short (implode (lit "v44")))])
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v38"))), Ident («namespace».Short (implode (lit "v37")))])
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))),
          (Pcon (some («namespace».Short (implode (lit "Idiv"))))
              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                Pvar (implode (lit "v39"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (Log Andalso
                        (Log Orelse
                          (App Equality
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                  Ident («namespace».Short (implode (lit "v44")))],
                              Con (some («namespace».Short (implode (lit "X86_64")))) []])
                          (Log Orelse
                            (App Equality
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                    Ident («namespace».Short (implode (lit "v44")))],
                                Con (some («namespace».Short (implode (lit "Armv8")))) []])
                            (Log Orelse
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Con (some («namespace».Short (implode (lit "Mips")))) []])
                              (App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v44")))],
                                  Con (some («namespace».Short (implode (lit "Risc_v")))) []]))))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                                Ident («namespace».Short (implode (lit "v42")))],
                            Ident («namespace».Short (implode (lit "v44")))]))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v41")))],
                          Ident («namespace».Short (implode (lit "v44")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v40")))],
                        Ident («namespace».Short (implode (lit "v44")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v39")))],
                      Ident («namespace».Short (implode (lit "v44")))]))
                (App (Arith ast.Not BoolT)
                  [App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v42"))),
                        Ident («namespace».Short (implode (lit "v41")))]]))
              (If
                (App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                        Ident («namespace».Short (implode (lit "v44")))],
                    Con (some («namespace».Short (implode (lit "X86_64")))) []])
                (Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v42"))), Lit (IntLit (int_of_num 0))])
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v41"))), Lit (IntLit (int_of_num 2))]))
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))]))
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v39"))), Lit (IntLit (int_of_num 2))]]))
                (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))]))

/- HOL4: from_labProg_env_43 = write «asm_arith_ok» asm_arith_ok_v from_labProg_env_42 -/
def from_labProg_env_43 : sem_env v := write (implode (lit "asm_arith_ok")) asm_arith_ok_v from_labProg_env_42

/- HOL4: asm_fp_reg_ok_v =
  Closure (merge_env from_labProg_env_43 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v1»
       (App (Test (Compare Lt) IntT)
          [Var (Short «v2»); App Opapp [Var (Short «recordtypeasm_configseldeffp_reg_count»); Var (Short «v1»)]])) -/
def asm_fp_reg_ok_v : v :=
  Closure (merge_env from_labProg_env_43 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App (Test (Compare Lt) IntT)
        [Ident («namespace».Short (implode (lit "v2"))),
          App Opapp
            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeffp_reg_count"))),
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: from_labProg_env_44 = write «asm_fp_reg_ok» asm_fp_reg_ok_v from_labProg_env_43 -/
def from_labProg_env_44 : sem_env v :=
  write (implode (lit "asm_fp_reg_ok")) asm_fp_reg_ok_v from_labProg_env_43

/- HOL4: asm_fp_ok_v =
  Closure (merge_env from_labProg_env_44 (merge_env from_labProg_env init_env)) «v44»
    (Fun «v43»
       (Mat (Var (Short «v44»))
          [(Pcon (SOME (Short «Fpless»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Log Andalso
              (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v3»)]; Var (Short «v43»)])
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v2»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v1»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fplessequal»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
            Log Andalso
              (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v6»)]; Var (Short «v43»)])
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v5»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v4»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpequal»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
            Log Andalso
              (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v9»)]; Var (Short «v43»)])
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v8»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v7»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpabs»)) [Pvar «v11»; Pvar «v10»],
            Log Andalso
              (Log Andalso
                 (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v11»); Var (Short «v10»)]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v11»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v10»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpneg»)) [Pvar «v13»; Pvar «v12»],
            Log Andalso
              (Log Andalso
                 (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                    (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v13»); Var (Short «v12»)]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v13»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v12»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v15»; Pvar «v14»],
            Log Andalso (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v15»)]; Var (Short «v43»)])
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v14»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpadd»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                       (App (Test Equal IntT) [Var (Short «v18»); Var (Short «v17»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v18»)]; Var (Short «v43»)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v17»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v16»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpsub»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                       (App (Test Equal IntT) [Var (Short «v21»); Var (Short «v20»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v21»)]; Var (Short «v43»)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v20»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v19»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpmul»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                       (App (Test Equal IntT) [Var (Short «v24»); Var (Short «v23»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v24»)]; Var (Short «v43»)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v23»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v22»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpdiv»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (If (App Opapp [Var (Short «recordtypeasm_configseldeftwo_reg_arith»); Var (Short «v43»)])
                       (App (Test Equal IntT) [Var (Short «v27»); Var (Short «v26»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]))
                    (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v27»)]; Var (Short «v43»)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v26»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v25»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpfma»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
            Log Andalso
              (Log Andalso
                 (Log Andalso
                    (Log Andalso
                       (App Equality
                          [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v43»)];
                           Con (SOME (Short «Armv7»)) []])
                       (App (Test (Compare Lt) IntT)
                          [Lit (IntLit 2);
                           App Opapp [Var (Short «recordtypeasm_configseldeffp_reg_count»); Var (Short «v43»)]]))
                    (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v30»)]; Var (Short «v43»)]))
                 (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v29»)]; Var (Short «v43»)]))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v28»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpmov»)) [Pvar «v32»; Pvar «v31»],
            Log Andalso (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v32»)]; Var (Short «v43»)])
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v31»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
            Log Andalso
              (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v35»)]; Var (Short «v43»)])
                 (If
                    (App (Test Equal IntT)
                       [App Opapp
                          [Var (Short «asm_arch_width_bits»);
                           App Opapp
                             [Var (Short «asm_arch_wordsize»);
                              App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v43»)]]];
                        Lit (IntLit 32)])
                    (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v35»); Var (Short «v34»)]])
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v34»)]; Var (Short «v43»)]))
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v33»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
            Log Andalso
              (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v37»)]; Var (Short «v43»)])
                 (If
                    (App (Test Equal IntT)
                       [App Opapp
                          [Var (Short «asm_arch_width_bits»);
                           App Opapp
                             [Var (Short «asm_arch_wordsize»);
                              App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v43»)]]];
                        Lit (IntLit 32)])
                    (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v37»); Var (Short «v36»)]])
                       (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v36»)]; Var (Short «v43»)]))
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v38»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fptoint»)) [Pvar «v40»; Pvar «v39»],
            Log Andalso (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v40»)]; Var (Short «v43»)])
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v39»)]; Var (Short «v43»)]));
           (Pcon (SOME (Short «Fpfromint»)) [Pvar «v42»; Pvar «v41»],
            Log Andalso (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v41»)]; Var (Short «v43»)])
              (App Opapp [App Opapp [Var (Short «asm_fp_reg_ok»); Var (Short «v42»)]; Var (Short «v43»)]))])) -/
def asm_fp_ok_v : v :=
  Closure (merge_env from_labProg_env_44 (merge_env from_labProg_env init_env)) (implode (lit "v44"))
    (Fun (implode (lit "v43"))
      (Mat (Ident («namespace».Short (implode (lit "v44"))))
        [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v43")))])
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v6")))],
                    Ident («namespace».Short (implode (lit "v43")))])
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v5")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v9")))],
                    Ident («namespace».Short (implode (lit "v43")))])
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Log Andalso
              (Log Andalso
                (If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                      Ident («namespace».Short (implode (lit "v43")))])
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))]])
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v10")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
              [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Log Andalso
              (Log Andalso
                (If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                      Ident («namespace».Short (implode (lit "v43")))])
                  (App (Arith ast.Not BoolT)
                    [App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]])
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v13")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v12")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v15")))],
                  Ident («namespace».Short (implode (lit "v43")))])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v14")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v43")))])
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v18"))),
                        Ident («namespace».Short (implode (lit "v17")))])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v18")))],
                      Ident («namespace».Short (implode (lit "v43")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v17")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v16")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v43")))])
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v21"))),
                        Ident («namespace».Short (implode (lit "v20")))])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v21")))],
                      Ident («namespace».Short (implode (lit "v43")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v20")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v19")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v43")))])
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v24"))),
                        Ident («namespace».Short (implode (lit "v23")))])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v24")))],
                      Ident («namespace».Short (implode (lit "v43")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v23")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v22")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
              [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeftwo_reg_arith"))),
                        Ident («namespace».Short (implode (lit "v43")))])
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v27"))),
                        Ident («namespace».Short (implode (lit "v26")))])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v27")))],
                      Ident («namespace».Short (implode (lit "v43")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v26")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v25")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
            Log Andalso
              (Log Andalso
                (Log Andalso
                  (Log Andalso
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                            Ident («namespace».Short (implode (lit "v43")))],
                        Con (some («namespace».Short (implode (lit "Armv7")))) []])
                    (App (Test (Compare Lt) IntT)
                      [Lit (IntLit (int_of_num 2)),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeffp_reg_count"))),
                            Ident («namespace».Short (implode (lit "v43")))]]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                          Ident («namespace».Short (implode (lit "v30")))],
                      Ident («namespace».Short (implode (lit "v43")))]))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v29")))],
                    Ident («namespace».Short (implode (lit "v43")))]))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v28")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v32")))],
                  Ident («namespace».Short (implode (lit "v43")))])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v31")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
              [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v35")))],
                    Ident («namespace».Short (implode (lit "v43")))])
                (If
                  (App (Test ast.Equal IntT)
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_arch_width_bits"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "asm_arch_wordsize"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                  Ident («namespace».Short (implode (lit "v43")))]]],
                      Lit (IntLit (int_of_num 32))])
                  (Log Andalso
                    (App (Arith ast.Not BoolT)
                      [App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v35"))),
                            Ident («namespace».Short (implode (lit "v34")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v34")))],
                        Ident («namespace».Short (implode (lit "v43")))]))
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v33")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
              [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
            Log Andalso
              (Log Andalso
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                        Ident («namespace».Short (implode (lit "v37")))],
                    Ident («namespace».Short (implode (lit "v43")))])
                (If
                  (App (Test ast.Equal IntT)
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_arch_width_bits"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "asm_arch_wordsize"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                  Ident («namespace».Short (implode (lit "v43")))]]],
                      Lit (IntLit (int_of_num 32))])
                  (Log Andalso
                    (App (Arith ast.Not BoolT)
                      [App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Ident («namespace».Short (implode (lit "v36")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v36")))],
                        Ident («namespace».Short (implode (lit "v43")))]))
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v38")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
              [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v40")))],
                  Ident («namespace».Short (implode (lit "v43")))])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v39")))],
                  Ident («namespace».Short (implode (lit "v43")))])),
          (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v41")))],
                  Ident («namespace».Short (implode (lit "v43")))])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_fp_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v42")))],
                  Ident («namespace».Short (implode (lit "v43")))]))]))

/- HOL4: from_labProg_env_45 = write «asm_fp_ok» asm_fp_ok_v from_labProg_env_44 -/
def from_labProg_env_45 : sem_env v := write (implode (lit "asm_fp_ok")) asm_fp_ok_v from_labProg_env_44

/- HOL4: asm_int_offset_ok_v =
  Closure (merge_env from_labProg_env_45 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Let (SOME «v3») (Var (Short «v4»))
          (Mat (Var (Short «v3»))
             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
               Log Andalso (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v5»)])
                 (App (Test (Compare Leq) IntT) [Var (Short «v5»); Var (Short «v1»)]))]))) -/
def asm_int_offset_ok_v : v :=
  Closure (merge_env from_labProg_env_45 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Let (some (implode (lit "v3"))) (Ident («namespace».Short (implode (lit "v4"))))
        (Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v5")))])
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]))])))

/- HOL4: from_labProg_env_46 = write «asm_int_offset_ok» asm_int_offset_ok_v from_labProg_env_45 -/
def from_labProg_env_46 : sem_env v :=
  write (implode (lit "asm_int_offset_ok")) asm_int_offset_ok_v from_labProg_env_45

/- HOL4: asm_inst_ok_v =
  Closure (merge_env from_labProg_env_46 (merge_env from_labProg_env init_env)) «v10»
    (Fun «v11»
       (Mat (Var (Short «v10»))
          [(Pcon (SOME (Short «Skip»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v2»)]; Var (Short «v11»)]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v3»],
            App Opapp [App Opapp [Var (Short «asm_arith_ok»); Var (Short «v3»)]; Var (Short «v11»)]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v5»; Pvar «v4»],
                Log Andalso
                  (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v7»)]; Var (Short «v11»)])
                     (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v5»)]; Var (Short «v11»)]))
                  (If
                     (Log Orelse (App Equality [Var (Short «v8»); Con (SOME (Short «Load»)) []])
                        (Log Orelse (App Equality [Var (Short «v8»); Con (SOME (Short «Store»)) []])
                           (Log Orelse (App Equality [Var (Short «v8»); Con (SOME (Short «Load32»)) []])
                              (App Equality [Var (Short «v8»); Con (SOME (Short «Store32»)) []]))))
                     (App Opapp
                        [App Opapp
                           [Var (Short «asm_int_offset_ok»);
                            App Opapp [Var (Short «recordtypeasm_configseldefaddr_offset»); Var (Short «v11»)]];
                         Var (Short «v4»)])
                     (If
                        (Log Orelse (App Equality [Var (Short «v8»); Con (SOME (Short «Load16»)) []])
                           (App Equality [Var (Short «v8»); Con (SOME (Short «Store16»)) []]))
                        (Log Andalso
                           (App Opapp
                              [App Opapp
                                 [Var (Short «asm_int_offset_ok»);
                                  App Opapp [Var (Short «recordtypeasm_configseldefhw_offset»); Var (Short «v11»)]];
                               Var (Short «v4»)])
                           (App (Arith Not BoolT)
                              [App Equality
                                 [App Opapp [Var (Short «recordtypeasm_configseldefisa»); Var (Short «v11»)];
                                  Con (SOME (Short «Ag32»)) []]]))
                        (App Opapp
                           [App Opapp
                              [Var (Short «asm_int_offset_ok»);
                               App Opapp [Var (Short «recordtypeasm_configseldefbyte_offset»); Var (Short «v11»)]];
                            Var (Short «v4»)]))))]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v9»],
            App Opapp [App Opapp [Var (Short «asm_fp_ok»); Var (Short «v9»)]; Var (Short «v11»)])])) -/
def asm_inst_ok_v : v :=
  Closure (merge_env from_labProg_env_46 (merge_env from_labProg_env init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Ident («namespace».Short (implode (lit "v10"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v3"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_arith_ok"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v11")))]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Log Andalso
                    (Log Andalso
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v11")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v11")))]))
                    (If
                      (Log Orelse
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Con (some («namespace».Short (implode (lit "Load")))) []])
                        (Log Orelse
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con (some («namespace».Short (implode (lit "Store")))) []])
                          (Log Orelse
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v8"))),
                                Con (some («namespace».Short (implode (lit "Load32")))) []])
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v8"))),
                                Con (some («namespace».Short (implode (lit "Store32")))) []]))))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_int_offset_ok"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefaddr_offset"))),
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (If
                        (Log Orelse
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con (some («namespace».Short (implode (lit "Load16")))) []])
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con (some («namespace».Short (implode (lit "Store16")))) []]))
                        (Log Andalso
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "asm_int_offset_ok"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefhw_offset"))),
                                      Ident («namespace».Short (implode (lit "v11")))]],
                              Ident («namespace».Short (implode (lit "v4")))])
                          (App (Arith ast.Not BoolT)
                            [App Equality
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefisa"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Con (some («namespace».Short (implode (lit "Ag32")))) []]]))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "asm_int_offset_ok"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefbyte_offset"))),
                                    Ident («namespace».Short (implode (lit "v11")))]],
                            Ident («namespace».Short (implode (lit "v4")))]))))]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v9"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_fp_ok"))),
                    Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v11")))])]))

/- HOL4: from_labProg_env_47 = write «asm_inst_ok» asm_inst_ok_v from_labProg_env_46 -/
def from_labProg_env_47 : sem_env v := write (implode (lit "asm_inst_ok")) asm_inst_ok_v from_labProg_env_46

/- HOL4: asm_cmp_ok_v =
  Closure (merge_env from_labProg_env_47 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Fun «v1»
             (Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v3»)]; Var (Short «v1»)])
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «asm_reg_imm_ok»); Con (SOME (Short «Inr»)) [Var (Short «v2»)]];
                       Var (Short «v4»)]; Var (Short «v1»)]))))) -/
def asm_cmp_ok_v : v :=
  Closure (merge_env from_labProg_env_47 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v1"))
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_reg_imm_ok"))),
                        Con (some («namespace».Short (implode (lit "Inr"))))
                          [Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v1")))])))))

/- HOL4: from_labProg_env_48 = write «asm_cmp_ok» asm_cmp_ok_v from_labProg_env_47 -/
def from_labProg_env_48 : sem_env v := write (implode (lit "asm_cmp_ok")) asm_cmp_ok_v from_labProg_env_47

/- HOL4: asm_asm_ok_v =
  Closure (merge_env from_labProg_env_48 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Inst»)) [Pvar «v1»],
            App Opapp [App Opapp [Var (Short «asm_inst_ok»); Var (Short «v1»)]; Var (Short «v13»)]);
           (Pcon (SOME (Short «Jump_1»)) [Pvar «v2»],
            App Opapp
              [App Opapp
                 [App Opapp
                    [Var (Short «asm_offset_ok»);
                     App Opapp [Var (Short «recordtypeasm_configseldefcode_alignment»); Var (Short «v13»)]];
                  App Opapp [Var (Short «recordtypeasm_configseldefjump_offset»); Var (Short «v13»)]]; Var (Short «v2»)]);
           (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
            Log Andalso
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «asm_offset_ok»);
                        App Opapp [Var (Short «recordtypeasm_configseldefcode_alignment»); Var (Short «v13»)]];
                     App Opapp [Var (Short «recordtypeasm_configseldefcjump_offset»); Var (Short «v13»)]];
                  Var (Short «v3»)])
              (App Opapp
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «asm_cmp_ok»); Var (Short «v6»)]; Var (Short «v5»)];
                     Var (Short «v4»)]; Var (Short «v13»)]));
           (Pcon (SOME (Short «Call»)) [Pvar «v8»],
            Log Andalso
              (Mat (App Opapp [Var (Short «recordtypeasm_configseldeflink_reg»); Var (Short «v13»)])
                 [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                  (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                   App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v7»)]; Var (Short «v13»)])])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «asm_offset_ok»);
                        App Opapp [Var (Short «recordtypeasm_configseldefcode_alignment»); Var (Short «v13»)]];
                     App Opapp [Var (Short «recordtypeasm_configseldefjump_offset»); Var (Short «v13»)]];
                  Var (Short «v8»)]));
           (Pcon (SOME (Short «Jumpreg»)) [Pvar «v9»],
            App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v9»)]; Var (Short «v13»)]);
           (Pcon (SOME (Short «Loc»)) [Pvar «v11»; Pvar «v10»],
            Log Andalso (App Opapp [App Opapp [Var (Short «asm_reg_ok»); Var (Short «v11»)]; Var (Short «v13»)])
              (App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Short «asm_offset_ok»);
                        App Opapp [Var (Short «recordtypeasm_configseldefcode_alignment»); Var (Short «v13»)]];
                     App Opapp [Var (Short «recordtypeasm_configseldefloc_offset»); Var (Short «v13»)]];
                  Var (Short «v10»)]))])) -/
def asm_asm_ok_v : v :=
  Closure (merge_env from_labProg_env_48 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_inst_ok"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v13")))]),
          (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v2"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "asm_offset_ok"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefcode_alignment"))),
                            Ident («namespace».Short (implode (lit "v13")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefjump_offset"))),
                        Ident («namespace».Short (implode (lit "v13")))]],
                Ident («namespace».Short (implode (lit "v2")))]),
          (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_offset_ok"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefcode_alignment"))),
                              Ident («namespace».Short (implode (lit "v13")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefcjump_offset"))),
                          Ident («namespace».Short (implode (lit "v13")))]],
                  Ident («namespace».Short (implode (lit "v3")))])
              (App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "asm_cmp_ok"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v5")))],
                      Ident («namespace».Short (implode (lit "v4")))],
                  Ident («namespace».Short (implode (lit "v13")))])),
          (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v8"))],
            Log Andalso
              (Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldeflink_reg"))),
                    Ident («namespace».Short (implode (lit "v13")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v13")))])])
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_offset_ok"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefcode_alignment"))),
                              Ident («namespace».Short (implode (lit "v13")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefjump_offset"))),
                          Ident («namespace».Short (implode (lit "v13")))]],
                  Ident («namespace».Short (implode (lit "v8")))])),
          (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v9"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                    Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v13")))]),
          (Pcon (some («namespace».Short (implode (lit "Loc"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Log Andalso
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "asm_reg_ok"))),
                      Ident («namespace».Short (implode (lit "v11")))],
                  Ident («namespace».Short (implode (lit "v13")))])
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_offset_ok"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefcode_alignment"))),
                              Ident («namespace».Short (implode (lit "v13")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefloc_offset"))),
                          Ident («namespace».Short (implode (lit "v13")))]],
                  Ident («namespace».Short (implode (lit "v10")))]))]))

/- HOL4: from_labProg_env_49 = write «asm_asm_ok» asm_asm_ok_v from_labProg_env_48 -/
def from_labProg_env_49 : sem_env v := write (implode (lit "asm_asm_ok")) asm_asm_ok_v from_labProg_env_48

/- HOL4: lab_to_target_zero_labs_acc_of_v =
  Closure (merge_env from_labProg_env_49 (merge_env from_labProg_env init_env)) «v16»
    (Fun «v17»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Jump_2»)) [Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Con NONE []];
                      Var (Short «v17»)]) (Var (Short «v17»)))]);
           (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v5»; Pvar «v4»],
                If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Con NONE []];
                      Var (Short «v17»)]) (Var (Short «v17»)))]);
           (Pcon (SOME (Short «Call_1»)) [Pvar «v10»],Var (Short «v17»));
           (Pcon (SOME (Short «Locvalue»)) [Pvar «v14»; Pvar «v13»],
            Mat (Var (Short «v13»))
              [(Pcon (SOME (Short «Lab»)) [Pvar «v12»; Pvar «v11»],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v12»)]; Con NONE []];
                      Var (Short «v17»)]) (Var (Short «v17»)))]);
           (Pcon (SOME (Short «Callffi»)) [Pvar «v15»],Var (Short «v17»));
           (Pcon (SOME (Short «Install»)) [],Var (Short «v17»)); (Pcon (SOME (Short «Halt»)) [],Var (Short «v17»))])) -/
def lab_to_target_zero_labs_acc_of_v : v :=
  Closure (merge_env from_labProg_env_49 (merge_env from_labProg_env init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v17"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Con none []],
                        Ident («namespace».Short (implode (lit "v17")))])
                    (Ident («namespace».Short (implode (lit "v17")))))]),
          (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con none []],
                        Ident («namespace».Short (implode (lit "v17")))])
                    (Ident («namespace».Short (implode (lit "v17")))))]),
          (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v10"))],
            Ident («namespace».Short (implode (lit "v17")))),
          (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
            Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon (some («namespace».Short (implode (lit "Lab"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con none []],
                        Ident («namespace».Short (implode (lit "v17")))])
                    (Ident («namespace».Short (implode (lit "v17")))))]),
          (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v15"))],
            Ident («namespace».Short (implode (lit "v17")))),
          (Pcon (some («namespace».Short (implode (lit "Install")))) [],
            Ident («namespace».Short (implode (lit "v17")))),
          (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
            Ident («namespace».Short (implode (lit "v17"))))]))

/- HOL4: from_labProg_env_50 =
  write «lab_to_target_zero_labs_acc_of» lab_to_target_zero_labs_acc_of_v from_labProg_env_49 -/
def from_labProg_env_50 : sem_env v :=
  write (implode (lit "lab_to_target_zero_labs_acc_of")) lab_to_target_zero_labs_acc_of_v from_labProg_env_49

/- HOL4: lab_to_target_line_get_zero_labs_acc_v =
  Closure (merge_env from_labProg_env_50 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v11»))
          [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v12»));
           (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Var (Short «v12»));
           (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
            App Opapp [App Opapp [Var (Short «lab_to_target_zero_labs_acc_of»); Var (Short «v10»)]; Var (Short «v12»)])])) -/
def lab_to_target_line_get_zero_labs_acc_v : v :=
  Closure (merge_env from_labProg_env_50 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v11"))))
        [(Pcon (some («namespace».Short (implode (lit "Label"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v12")))),
          (Pcon (some («namespace».Short (implode (lit "Asm"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Ident («namespace».Short (implode (lit "v12")))),
          (Pcon (some («namespace».Short (implode (lit "Labasm"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "lab_to_target_zero_labs_acc_of"))),
                    Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v12")))])]))

/- HOL4: from_labProg_env_51 =
  write «lab_to_target_line_get_zero_labs_acc» lab_to_target_line_get_zero_labs_acc_v from_labProg_env_50 -/
def from_labProg_env_51 : sem_env v :=
  write (implode (lit "lab_to_target_line_get_zero_labs_acc")) lab_to_target_line_get_zero_labs_acc_v
    from_labProg_env_50

/- HOL4: lab_to_target_sec_get_zero_labs_acc_v =
  Closure (merge_env from_labProg_env_51 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v4»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Section»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp
                 [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «lab_to_target_line_get_zero_labs_acc»)];
                  Var (Short «v4»)]; Var (Short «v2»)])])) -/
def lab_to_target_sec_get_zero_labs_acc_v : v :=
  Closure (merge_env from_labProg_env_51 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Section"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                        Ident («namespace».Short (implode (lit "lab_to_target_line_get_zero_labs_acc")))],
                    Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_labProg_env_52 =
  write «lab_to_target_sec_get_zero_labs_acc» lab_to_target_sec_get_zero_labs_acc_v from_labProg_env_51 -/
def from_labProg_env_52 : sem_env v :=
  write (implode (lit "lab_to_target_sec_get_zero_labs_acc")) lab_to_target_sec_get_zero_labs_acc_v from_labProg_env_51

/- HOL4: lab_to_target_get_zero_labs_acc_v =
  Closure (merge_env from_labProg_env_52 (merge_env from_labProg_env init_env)) «v1»
    (App Opapp
       [App Opapp
          [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «lab_to_target_sec_get_zero_labs_acc»)];
           Con (SOME (Short «Ln»)) []]; Var (Short «v1»)]) -/
def lab_to_target_get_zero_labs_acc_v : v :=
  Closure (merge_env from_labProg_env_52 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                Ident («namespace».Short (implode (lit "lab_to_target_sec_get_zero_labs_acc")))],
            Con (some («namespace».Short (implode (lit "Ln")))) []],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_labProg_env_53 =
  write «lab_to_target_get_zero_labs_acc» lab_to_target_get_zero_labs_acc_v from_labProg_env_52 -/
def from_labProg_env_53 : sem_env v :=
  write (implode (lit "lab_to_target_get_zero_labs_acc")) lab_to_target_get_zero_labs_acc_v from_labProg_env_52

/- HOL4: sptree_lrnext_v =
  Recclosure (merge_env from_labProg_env_53 (merge_env from_labProg_env init_env))
    [(«sptree_lrnext»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 1))
        (App (Arith Mul IntT)
           [Lit (IntLit 2);
            App Opapp
              [Var (Short «sptree_lrnext»);
               App (Arith (Div RoundDown) IntT)
                 [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»))); Lit (IntLit 2)]]]))] «sptree_lrnext» -/
def sptree_lrnext_v : v :=
  Recclosure (merge_env from_labProg_env_53 (merge_env from_labProg_env init_env))
    [(implode (lit "sptree_lrnext"), implode (lit "v1"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Lit (IntLit (int_of_num 1)))
          (App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 2)),
              App Opapp
                [Ident («namespace».Short (implode (lit "sptree_lrnext"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                        (If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                      Lit (IntLit (int_of_num 2))]]]))]
    (implode (lit "sptree_lrnext"))

/- HOL4: from_labProg_env_54 = write «sptree_lrnext» sptree_lrnext_v from_labProg_env_53 -/
def from_labProg_env_54 : sem_env v :=
  write (implode (lit "sptree_lrnext")) sptree_lrnext_v from_labProg_env_53

/- HOL4: sptree_foldi_v =
  Recclosure (merge_env from_labProg_env_54 (merge_env from_labProg_env init_env))
    [(«sptree_foldi»,«v9»,
      Fun «v10»
        (Fun «v12»
           (Fun «v11»
              (Mat (Var (Short «v11»))
                 [(Pcon (SOME (Short «Ln»)) [],Var (Short «v12»));
                  (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «v9»); Var (Short «v10»)]; Var (Short «v1»)]; Var (Short «v12»)]);
                  (Pcon (SOME (Short «Bn»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2») (App Opapp [Var (Short «sptree_lrnext»); Var (Short «v10»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «sptree_foldi»); Var (Short «v9»)];
                               App (Arith Add IntT) [Var (Short «v10»); Var (Short «v2»)]];
                            App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «sptree_foldi»); Var (Short «v9»)];
                                     App (Arith Add IntT)
                                       [Var (Short «v10»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]]];
                                  Var (Short «v12»)]; Var (Short «v4»)]]; Var (Short «v3»)]));
                  (Pcon (SOME (Short «Bs»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                   Let (SOME «v5») (App Opapp [Var (Short «sptree_lrnext»); Var (Short «v10»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «sptree_foldi»); Var (Short «v9»)];
                               App (Arith Add IntT) [Var (Short «v10»); Var (Short «v5»)]];
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «v9»); Var (Short «v10»)]; Var (Short «v7»)];
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «sptree_foldi»); Var (Short «v9»)];
                                        App (Arith Add IntT)
                                          [Var (Short «v10»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v5»)]]];
                                     Var (Short «v12»)]; Var (Short «v8»)]]]; Var (Short «v6»)]))]))))] «sptree_foldi» -/
def sptree_foldi_v : v :=
  Recclosure (merge_env from_labProg_env_54 (merge_env from_labProg_env init_env))
    [(implode (lit "sptree_foldi"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v12"))
            (Fun (implode (lit "v11"))
              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                    Ident («namespace».Short (implode (lit "v12")))),
                  (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v12")))]),
                  (Pcon (some («namespace».Short (implode (lit "Bn"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lrnext"))),
                          Ident («namespace».Short (implode (lit "v10")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_foldi"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v2")))]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_foldi"))),
                                              Ident («namespace».Short (implode (lit "v9")))],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              App (Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 2)),
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Ident («namespace».Short (implode (lit "v3")))])),
                  (Pcon (some («namespace».Short (implode (lit "Bs"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Let (some (implode (lit "v5")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lrnext"))),
                          Ident («namespace».Short (implode (lit "v10")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_foldi"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sptree_foldi"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                  App (Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 2)),
                                                      Ident («namespace».Short (implode (lit "v5")))]]],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))]]],
                          Ident («namespace».Short (implode (lit "v6")))]))]))))]
    (implode (lit "sptree_foldi"))

/- HOL4: from_labProg_env_55 = write «sptree_foldi» sptree_foldi_v from_labProg_env_54 -/
def from_labProg_env_55 : sem_env v := write (implode (lit "sptree_foldi")) sptree_foldi_v from_labProg_env_54

/- HOL4: sptree_toalist_v =
  Closure (merge_env from_labProg_env_55 (merge_env from_labProg_env init_env)) «v4_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «sptree_foldi»);
                 Fun «v3»
                   (Fun «v2»
                      (Fun «v1»
                         (Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])))];
              Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]; Var (Short «v4_x_»)]) -/
def sptree_toalist_v : v :=
  Closure (merge_env from_labProg_env_55 (merge_env from_labProg_env init_env)) (implode (lit "v4_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "sptree_foldi"))),
                    Fun (implode (lit "v3"))
                      (Fun (implode (lit "v2"))
                        (Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v1")))])))],
                Lit (IntLit (int_of_num 0))],
            Con (some («namespace».Short (implode (lit "[]")))) []],
        Ident («namespace».Short (implode (lit "v4_x_")))])

/- HOL4: from_labProg_env_56 = write «sptree_toalist» sptree_toalist_v from_labProg_env_55 -/
def from_labProg_env_56 : sem_env v :=
  write (implode (lit "sptree_toalist")) sptree_toalist_v from_labProg_env_55

/- HOL4: lab_to_target_zero_labs_acc_exist_v =
  Closure (merge_env from_labProg_env_56 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v6»
       (Let (SOME «v5»)
          (App Opapp
             [Var (Short «sptree_toalist»); App Opapp [Var (Short «lab_to_target_get_zero_labs_acc»); Var (Short «v6»)]])
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «all»));
                 Fun «v4»
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v7»)])
                          [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                            App (Arith Not BoolT)
                              [App Equality
                                 [App Opapp [App Opapp [Var (Short «sptree_lookup»); Lit (IntLit 0)]; Var (Short «v1»)];
                                  Con (SOME (Short «None»)) []]])])])]; Var (Short «v5»)]))) -/
def lab_to_target_zero_labs_acc_exist_v : v :=
  Closure (merge_env from_labProg_env_56 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Let (some (implode (lit "v5")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "sptree_toalist"))),
            App Opapp
              [Ident («namespace».Short (implode (lit "lab_to_target_get_zero_labs_acc"))),
                Ident («namespace».Short (implode (lit "v6")))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                Fun (implode (lit "v4"))
                  (Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                              App (Arith ast.Not BoolT)
                                [App Equality
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                              Lit (IntLit (int_of_num 0))],
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Con (some («namespace».Short (implode (lit "None")))) []]])])])],
            Ident («namespace».Short (implode (lit "v5")))])))

/- HOL4: from_labProg_env_57 =
  write «lab_to_target_zero_labs_acc_exist» lab_to_target_zero_labs_acc_exist_v from_labProg_env_56 -/
def from_labProg_env_57 : sem_env v :=
  write (implode (lit "lab_to_target_zero_labs_acc_exist")) lab_to_target_zero_labs_acc_exist_v from_labProg_env_56

/- HOL4: lab_to_target_section_labels_v =
  Recclosure (merge_env from_labProg_env_57 (merge_env from_labProg_env init_env))
    [(«lab_to_target_section_labels»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v13»); Var (Short «v15»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                Mat (Var (Short «v12»))
                  [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                    If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [Var (Short «lab_to_target_section_labels»);
                                App (Arith Add IntT) [Var (Short «v13»); Var (Short «v1»)]]; Var (Short «v11»)];
                          Var (Short «v15»)])
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [Var (Short «lab_to_target_section_labels»);
                                App (Arith Add IntT) [Var (Short «v13»); Var (Short «v1»)]]; Var (Short «v11»)];
                          Con (SOME (Short «::»))
                            [Con NONE [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v13»); Var (Short «v1»)]];
                             Var (Short «v15»)]]));
                   (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «lab_to_target_section_labels»);
                             App (Arith Add IntT) [Var (Short «v13»); Var (Short «v4»)]]; Var (Short «v11»)];
                       Var (Short «v15»)]);
                   (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «lab_to_target_section_labels»);
                             App (Arith Add IntT) [Var (Short «v13»); Var (Short «v7»)]]; Var (Short «v11»)];
                       Var (Short «v15»)])])])))] «lab_to_target_section_labels» -/
def lab_to_target_section_labels_v : v :=
  Recclosure (merge_env from_labProg_env_57 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_section_labels"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Mat (Ident («namespace».Short (implode (lit "v12"))))
                    [(Pcon (some («namespace».Short (implode (lit "Label"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_section_labels"))),
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v13"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v15")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_section_labels"))),
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v13"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v13"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v15")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Asm"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_section_labels"))),
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v13"))),
                                        Ident («namespace».Short (implode (lit "v4")))]],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v15")))]),
                      (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                          [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                            Pvar (implode (lit "v7"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_section_labels"))),
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v13"))),
                                        Ident («namespace».Short (implode (lit "v7")))]],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v15")))])])])))]
    (implode (lit "lab_to_target_section_labels"))

/- HOL4: from_labProg_env_58 = write «lab_to_target_section_labels» lab_to_target_section_labels_v from_labProg_env_57 -/
def from_labProg_env_58 : sem_env v :=
  write (implode (lit "lab_to_target_section_labels")) lab_to_target_section_labels_v from_labProg_env_57

/- HOL4: lab_to_target_compute_labels_alt_v =
  Recclosure (merge_env from_labProg_env_58 (merge_env from_labProg_env init_env))
    [(«lab_to_target_compute_labels_alt»,«v11»,
      Fun «v9»
        (Fun «v10»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v10»));
               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «Section»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «lab_to_target_section_labels»); Var (Short «v11»)];
                             Var (Short «v5»)]; Con (SOME (Short «[]»)) []])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «lab_to_target_compute_labels_alt»); Var (Short «v2»)];
                                 Var (Short «v7»)];
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v6»)];
                                    App Opapp
                                      [Var (Short «sptree_fromalist»);
                                       Con (SOME (Short «::»))
                                         [Con NONE [Lit (IntLit 0); Var (Short «v11»)]; Var (Short «v1»)]]];
                                 Var (Short «v10»)]])]))])])))] «lab_to_target_compute_labels_alt» -/
def lab_to_target_compute_labels_alt_v : v :=
  Recclosure (merge_env from_labProg_env_58 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_compute_labels_alt"), implode (lit "v11"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v10")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "Section"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_section_labels"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "lab_to_target_compute_labels_alt"))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Lit (IntLit (int_of_num 0)),
                                                        Ident («namespace».Short (implode (lit "v11")))],
                                                    Ident («namespace».Short (implode (lit "v1")))]]],
                                        Ident («namespace».Short (implode (lit "v10")))]])]))])])))]
    (implode (lit "lab_to_target_compute_labels_alt"))

/- HOL4: from_labProg_env_59 =
  write «lab_to_target_compute_labels_alt» lab_to_target_compute_labels_alt_v from_labProg_env_58 -/
def from_labProg_env_59 : sem_env v :=
  write (implode (lit "lab_to_target_compute_labels_alt")) lab_to_target_compute_labels_alt_v from_labProg_env_58

/- HOL4: lab_to_target_enc_lines_again_v =
  Recclosure (merge_env from_labProg_env_59 (merge_env from_labProg_env init_env))
    [(«lab_to_target_enc_lines_again»,«v26»,
      Fun «v25»
        (Fun «v27»
           (Fun «v24»
              (Fun «v29»
                 (Fun «v28»
                    (Mat (Var (Short «v29»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «v28»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)];
                                Con NONE [Var (Short «v27»); Var (Short «v1»)]])]);
                        (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
                         Mat (Var (Short «v23»))
                           [(Pcon (SOME (Short «Label»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                             Mat (Var (Short «v28»))
                               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «lab_to_target_enc_lines_again»); Var (Short «v26»)];
                                                Var (Short «v25»)];
                                             App (Arith Add IntT) [Var (Short «v27»); Var (Short «v5»)]];
                                          Var (Short «v24»)]; Var (Short «v22»)];
                                    Con NONE
                                      [Con (SOME (Short «::»))
                                         [Con (SOME (Short «Label»))
                                            [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»)];
                                       Var (Short «v3»)]])]);
                            (Pcon (SOME (Short «Asm»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                             Mat (Var (Short «v28»))
                               [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                 App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «lab_to_target_enc_lines_again»); Var (Short «v26»)];
                                                Var (Short «v25»)];
                                             App (Arith Add IntT) [Var (Short «v27»); Var (Short «v10»)]];
                                          Var (Short «v24»)]; Var (Short «v22»)];
                                    Con NONE
                                      [Con (SOME (Short «::»))
                                         [Con (SOME (Short «Asm»))
                                            [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]; Var (Short «v9»)];
                                       Var (Short «v8»)]])]);
                            (Pcon (SOME (Short «Labasm»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                             Mat (Var (Short «v28»))
                               [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                 Let (SOME «v15»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «lab_to_target_get_jump_offset»); Var (Short «v21»)];
                                             Var (Short «v25»)]; Var (Short «v26»)]; Var (Short «v27»)])
                                   (If (App (Test Equal IntT) [Var (Short «v20»); Var (Short «v15»)])
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «lab_to_target_enc_lines_again»); Var (Short «v26»)];
                                                      Var (Short «v25»)];
                                                   App (Arith Add IntT) [Var (Short «v27»); Var (Short «v18»)]];
                                                Var (Short «v24»)]; Var (Short «v22»)];
                                          Con NONE
                                            [Con (SOME (Short «::»))
                                               [Con (SOME (Short «Labasm»))
                                                  [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»);
                                                   Var (Short «v18»)]; Var (Short «v17»)]; Var (Short «v16»)]])
                                      (Let (SOME «v14»)
                                         (App Opapp
                                            [Var (Short «v24»);
                                             App Opapp
                                               [App Opapp [Var (Short «lab_to_target_lab_inst»); Var (Short «v15»)];
                                                Var (Short «v21»)]])
                                         (Let (SOME «v13»)
                                            (App Opapp
                                               [App Opapp
                                                  [Var (Short «max»);
                                                   App Opapp [Var (Long «List» (Short «length»)); Var (Short «v14»)]];
                                                Var (Short «v18»)])
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «lab_to_target_enc_lines_again»);
                                                               Var (Short «v26»)]; Var (Short «v25»)];
                                                         App (Arith Add IntT) [Var (Short «v27»); Var (Short «v13»)]];
                                                      Var (Short «v24»)]; Var (Short «v22»)];
                                                Con NONE
                                                  [Con (SOME (Short «::»))
                                                     [Con (SOME (Short «Labasm»))
                                                        [Var (Short «v21»); Var (Short «v15»); Var (Short «v14»);
                                                         Var (Short «v13»)]; Var (Short «v17»)];
                                                   Log Andalso (Var (Short «v16»))
                                                     (App (Test Equal IntT) [Var (Short «v13»); Var (Short «v18»)])]])))))])])]))))))]
    «lab_to_target_enc_lines_again» -/
def lab_to_target_enc_lines_again_v : v :=
  Recclosure (merge_env from_labProg_env_59 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_enc_lines_again"), implode (lit "v26"),
        Fun (implode (lit "v25"))
          (Fun (implode (lit "v27"))
            (Fun (implode (lit "v24"))
              (Fun (implode (lit "v29"))
                (Fun (implode (lit "v28"))
                  (Mat (Ident («namespace».Short (implode (lit "v29"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v28"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "rev")))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v27"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon (some («namespace».Short (implode (lit "Label"))))
                                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v28"))))
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "lab_to_target_enc_lines_again"))),
                                                            Ident («namespace».Short (implode (lit "v26")))],
                                                        Ident («namespace».Short (implode (lit "v25")))],
                                                    App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v27"))),
                                                        Ident («namespace».Short (implode (lit "v5")))]],
                                                Ident («namespace».Short (implode (lit "v24")))],
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Label"))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Ident («namespace».Short (implode (lit "v6"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v3")))]])]),
                            (Pcon (some («namespace».Short (implode (lit "Asm"))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v28"))))
                                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "lab_to_target_enc_lines_again"))),
                                                            Ident («namespace».Short (implode (lit "v26")))],
                                                        Ident («namespace».Short (implode (lit "v25")))],
                                                    App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v27"))),
                                                        Ident («namespace».Short (implode (lit "v10")))]],
                                                Ident («namespace».Short (implode (lit "v24")))],
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Asm"))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Ident («namespace».Short (implode (lit "v11"))),
                                                    Ident («namespace».Short (implode (lit "v10")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v8")))]])]),
                            (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                                  Pvar (implode (lit "v18"))],
                              Mat (Ident («namespace».Short (implode (lit "v28"))))
                                [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                    Let (some (implode (lit "v15")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "lab_to_target_get_jump_offset"))),
                                                      Ident («namespace».Short (implode (lit "v21")))],
                                                  Ident («namespace».Short (implode (lit "v25")))],
                                              Ident («namespace».Short (implode (lit "v26")))],
                                          Ident («namespace».Short (implode (lit "v27")))])
                                      (If
                                        (App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v15")))])
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "lab_to_target_enc_lines_again"))),
                                                                Ident («namespace».Short (implode (lit "v26")))],
                                                            Ident («namespace».Short (implode (lit "v25")))],
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v27"))),
                                                            Ident («namespace».Short (implode (lit "v18")))]],
                                                    Ident («namespace».Short (implode (lit "v24")))],
                                                Ident («namespace».Short (implode (lit "v22")))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Labasm"))))
                                                      [Ident («namespace».Short (implode (lit "v21"))),
                                                        Ident («namespace».Short (implode (lit "v20"))),
                                                        Ident («namespace».Short (implode (lit "v19"))),
                                                        Ident («namespace».Short (implode (lit "v18")))],
                                                    Ident («namespace».Short (implode (lit "v17")))],
                                                Ident («namespace».Short (implode (lit "v16")))]])
                                        (Let (some (implode (lit "v14")))
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "lab_to_target_lab_inst"))),
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v21")))]])
                                          (Let (some (implode (lit "v13")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "length")))),
                                                        Ident («namespace».Short (implode (lit "v14")))]],
                                                Ident («namespace».Short (implode (lit "v18")))])
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "lab_to_target_enc_lines_again"))),
                                                                    Ident («namespace».Short (implode (lit "v26")))],
                                                                Ident («namespace».Short (implode (lit "v25")))],
                                                            App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v27"))),
                                                                Ident («namespace».Short (implode (lit "v13")))]],
                                                        Ident («namespace».Short (implode (lit "v24")))],
                                                    Ident («namespace».Short (implode (lit "v22")))],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "Labasm"))))
                                                          [Ident («namespace».Short (implode (lit "v21"))),
                                                            Ident («namespace».Short (implode (lit "v15"))),
                                                            Ident («namespace».Short (implode (lit "v14"))),
                                                            Ident («namespace».Short (implode (lit "v13")))],
                                                        Ident («namespace».Short (implode (lit "v17")))],
                                                    Log Andalso (Ident («namespace».Short (implode (lit "v16"))))
                                                      (App (Test ast.Equal IntT)
                                                        [Ident («namespace».Short (implode (lit "v13"))),
                                                          Ident
                                                            («namespace».Short
                                                              (implode (lit "v18")))])]])))))])])]))))))]
    (implode (lit "lab_to_target_enc_lines_again"))

/- HOL4: from_labProg_env_60 = write «lab_to_target_enc_lines_again» lab_to_target_enc_lines_again_v from_labProg_env_59 -/
def from_labProg_env_60 : sem_env v :=
  write (implode (lit "lab_to_target_enc_lines_again")) lab_to_target_enc_lines_again_v from_labProg_env_59

/- HOL4: lab_to_target_enc_secs_again_v =
  Recclosure (merge_env from_labProg_env_60 (merge_env from_labProg_env init_env))
    [(«lab_to_target_enc_secs_again»,«v14»,
      Fun «v15»
        (Fun «v16»
           (Fun «v17»
              (Fun «v18»
                 (Mat (Var (Short «v18»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Con NONE
                        [Con (SOME (Short «[]»)) []; App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
                     (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                      Mat (Var (Short «v13»))
                        [(Pcon (SOME (Short «Section»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
                          Let (SOME «v8»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «lab_to_target_enc_lines_again»); Var (Short «v15»)];
                                            Var (Short «v16»)]; Var (Short «v14»)]; Var (Short «v17»)];
                                   Var (Short «v10»)];
                                Con NONE
                                  [Con (SOME (Short «[]»)) [];
                                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]])
                            (Mat (Var (Short «v8»))
                               [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                 Mat (Var (Short «v6»))
                                   [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                     Let (SOME «v3»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «lab_to_target_enc_secs_again»); Var (Short «v5»)];
                                                    Var (Short «v15»)]; Var (Short «v16»)]; Var (Short «v17»)];
                                           Var (Short «v12»)])
                                       (Mat (Var (Short «v3»))
                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                            Con NONE
                                              [Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Section»))
                                                    [Var (Short «v11»); Var (Short «v7»); Var (Short «v9»)];
                                                  Var (Short «v2»)]; Log Andalso (Var (Short «v4»)) (Var (Short «v1»))])]))])]))])])))))]
    «lab_to_target_enc_secs_again» -/
def lab_to_target_enc_secs_again_v : v :=
  Recclosure (merge_env from_labProg_env_60 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_enc_secs_again"), implode (lit "v14"),
        Fun (implode (lit "v15"))
          (Fun (implode (lit "v16"))
            (Fun (implode (lit "v17"))
              (Fun (implode (lit "v18"))
                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Mat (Ident («namespace».Short (implode (lit "v13"))))
                        [(Pcon (some («namespace».Short (implode (lit "Section"))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Let (some (implode (lit "v8")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "lab_to_target_enc_lines_again"))),
                                                      Ident («namespace».Short (implode (lit "v15")))],
                                                  Ident («namespace».Short (implode (lit "v16")))],
                                              Ident («namespace».Short (implode (lit "v14")))],
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      App (Test (Compare Leq) IntT)
                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]])
                              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                          Let (some (implode (lit "v3")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "lab_to_target_enc_secs_again"))),
                                                                Ident («namespace».Short (implode (lit "v5")))],
                                                            Ident («namespace».Short (implode (lit "v15")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Ident («namespace».Short (implode (lit "v17")))],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Section"))))
                                                            [Ident («namespace».Short (implode (lit "v11"))),
                                                              Ident («namespace».Short (implode (lit "v7"))),
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      Log Andalso (Ident («namespace».Short (implode (lit "v4"))))
                                                        (Ident
                                                          («namespace».Short (implode (lit "v1"))))])]))])]))])])))))]
    (implode (lit "lab_to_target_enc_secs_again"))

/- HOL4: from_labProg_env_61 = write «lab_to_target_enc_secs_again» lab_to_target_enc_secs_again_v from_labProg_env_60 -/
def from_labProg_env_61 : sem_env v :=
  write (implode (lit "lab_to_target_enc_secs_again")) lab_to_target_enc_secs_again_v from_labProg_env_60

/- HOL4: lab_to_target_lines_upd_lab_len_v =
  Recclosure (merge_env from_labProg_env_61 (merge_env from_labProg_env init_env))
    [(«lab_to_target_lines_upd_lab_len»,«v14»,
      Fun «v15»
        (Fun «v16»
           (Mat (Var (Short «v15»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v16»)]; Var (Short «v14»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                Mat (Var (Short «v13»))
                  [(Pcon (SOME (Short «Label»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                    Let (SOME «v1»)
                      (If (App Opapp [Var (Short «even»); Var (Short «v14»)]) (Lit (IntLit 0)) (Lit (IntLit 1)))
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [Var (Short «lab_to_target_lines_upd_lab_len»);
                                App (Arith Add IntT) [Var (Short «v14»); Var (Short «v1»)]]; Var (Short «v12»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Label»)) [Var (Short «v4»); Var (Short «v3»); Var (Short «v1»)];
                             Var (Short «v16»)]]));
                   (Pcon (SOME (Short «Asm»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «lab_to_target_lines_upd_lab_len»);
                             App (Arith Add IntT) [Var (Short «v14»); Var (Short «v5»)]]; Var (Short «v12»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Asm»)) [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»)];
                          Var (Short «v16»)]]);
                   (Pcon (SOME (Short «Labasm»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «lab_to_target_lines_upd_lab_len»);
                             App (Arith Add IntT) [Var (Short «v14»); Var (Short «v8»)]]; Var (Short «v12»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Labasm»))
                            [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)];
                          Var (Short «v16»)]])])])))] «lab_to_target_lines_upd_lab_len» -/
def lab_to_target_lines_upd_lab_len_v : v :=
  Recclosure (merge_env from_labProg_env_61 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_lines_upd_lab_len"), implode (lit "v14"),
        Fun (implode (lit "v15"))
          (Fun (implode (lit "v16"))
            (Mat (Ident («namespace».Short (implode (lit "v15"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v16")))],
                      Ident («namespace».Short (implode (lit "v14")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Mat (Ident («namespace».Short (implode (lit "v13"))))
                    [(Pcon (some («namespace».Short (implode (lit "Label"))))
                          [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Let (some (implode (lit "v1")))
                          (If
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "even"))),
                                Ident («namespace».Short (implode (lit "v14")))])
                            (Lit (IntLit (int_of_num 0))) (Lit (IntLit (int_of_num 1))))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_lines_upd_lab_len"))),
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v14"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Label"))))
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Ident («namespace».Short (implode (lit "v3"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v16")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Asm"))))
                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_lines_upd_lab_len"))),
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v14"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Asm"))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v16")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                            Pvar (implode (lit "v8"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_lines_upd_lab_len"))),
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v14"))),
                                        Ident («namespace».Short (implode (lit "v8")))]],
                                Ident («namespace».Short (implode (lit "v12")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Labasm"))))
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    Ident («namespace».Short (implode (lit "v10"))),
                                    Ident («namespace».Short (implode (lit "v9"))),
                                    Ident («namespace».Short (implode (lit "v8")))],
                                Ident («namespace».Short (implode (lit "v16")))]])])])))]
    (implode (lit "lab_to_target_lines_upd_lab_len"))

/- HOL4: from_labProg_env_62 =
  write «lab_to_target_lines_upd_lab_len» lab_to_target_lines_upd_lab_len_v from_labProg_env_61 -/
def from_labProg_env_62 : sem_env v :=
  write (implode (lit "lab_to_target_lines_upd_lab_len")) lab_to_target_lines_upd_lab_len_v from_labProg_env_61

/- HOL4: lab_to_target_upd_lab_len_v =
  Recclosure (merge_env from_labProg_env_62 (merge_env from_labProg_env init_env))
    [(«lab_to_target_upd_lab_len»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
             Mat (Var (Short «v9»))
               [(Pcon (SOME (Short «Section»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Let (SOME «v4»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «lab_to_target_lines_upd_lab_len»); Var (Short «v10»)];
                          Var (Short «v6»)]; Con (SOME (Short «[]»)) []])
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Let (SOME «v1»)
                          (App Opapp
                             [App Opapp [Var (Short «lab_to_target_upd_lab_len»); Var (Short «v2»)]; Var (Short «v8»)])
                          (Con (SOME (Short «::»))
                             [Con (SOME (Short «Section»)) [Var (Short «v7»); Var (Short «v3»); Var (Short «v5»)];
                              Var (Short «v1»)]))]))])]))] «lab_to_target_upd_lab_len» -/
def lab_to_target_upd_lab_len_v : v :=
  Recclosure (merge_env from_labProg_env_62 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_upd_lab_len"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Mat (Ident («namespace».Short (implode (lit "v9"))))
                  [(Pcon (some («namespace».Short (implode (lit "Section"))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_lines_upd_lab_len"))),
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v6")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []])
                        (Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              Let (some (implode (lit "v1")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "lab_to_target_upd_lab_len"))),
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v8")))])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Section"))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v3"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v1")))]))]))])]))]
    (implode (lit "lab_to_target_upd_lab_len"))

/- HOL4: from_labProg_env_63 = write «lab_to_target_upd_lab_len» lab_to_target_upd_lab_len_v from_labProg_env_62 -/
def from_labProg_env_63 : sem_env v :=
  write (implode (lit "lab_to_target_upd_lab_len")) lab_to_target_upd_lab_len_v from_labProg_env_62

/- HOL4: lab_to_target_add_nop_v =
  Recclosure (merge_env from_labProg_env_63 (merge_env from_labProg_env init_env))
    [(«lab_to_target_add_nop»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Mat (Var (Short «v12»))
               [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Label»)) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)];
                    App Opapp [App Opapp [Var (Short «lab_to_target_add_nop»); Var (Short «v13»)]; Var (Short «v11»)]]);
                (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Asm»))
                      [Var (Short «v6»); App ListAppend [Var (Short «v5»); Var (Short «v13»)];
                       App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]]; Var (Short «v11»)]);
                (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Labasm»))
                      [Var (Short «v10»); Var (Short «v9»); App ListAppend [Var (Short «v8»); Var (Short «v13»)];
                       App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]]; Var (Short «v11»)])])]))]
    «lab_to_target_add_nop» -/
def lab_to_target_add_nop_v : v :=
  Recclosure (merge_env from_labProg_env_63 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_add_nop"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "Label"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Label"))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_add_nop"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              Ident («namespace».Short (implode (lit "v11")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Asm"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Asm"))))
                            [Ident («namespace».Short (implode (lit "v6"))),
                              App ListAppend
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                          Ident («namespace».Short (implode (lit "v11")))]),
                    (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                          Pvar (implode (lit "v7"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Labasm"))))
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v9"))),
                              App ListAppend
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))]],
                          Ident («namespace».Short (implode (lit "v11")))])])]))]
    (implode (lit "lab_to_target_add_nop"))

/- HOL4: from_labProg_env_64 = write «lab_to_target_add_nop» lab_to_target_add_nop_v from_labProg_env_63 -/
def from_labProg_env_64 : sem_env v :=
  write (implode (lit "lab_to_target_add_nop")) lab_to_target_add_nop_v from_labProg_env_63

/- HOL4: rich_list_replicate_v =
  Recclosure (merge_env from_labProg_env_64 (merge_env from_labProg_env init_env))
    [(«rich_list_replicate»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [Var (Short «rich_list_replicate»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; Var (Short «v2»)]])))] «rich_list_replicate» -/
def rich_list_replicate_v : v :=
  Recclosure (merge_env from_labProg_env_64 (merge_env from_labProg_env init_env))
    [(implode (lit "rich_list_replicate"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Short (implode (lit "[]")))) [])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_replicate"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                    Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "rich_list_replicate"))

/- HOL4: from_labProg_env_65 = write «rich_list_replicate» rich_list_replicate_v from_labProg_env_64 -/
def from_labProg_env_65 : sem_env v :=
  write (implode (lit "rich_list_replicate")) rich_list_replicate_v from_labProg_env_64

/- HOL4: lab_to_target_pad_bytes_v =
  Closure (merge_env from_labProg_env_65 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)])
             (If (App (Test (Compare Leq) IntT) [Var (Short «v3»); Var (Short «v1»)]) (Var (Short «v2»))
                (App Opapp
                   [App Opapp [Var (Short «list_take»); Var (Short «v3»)];
                    App ListAppend
                      [Var (Short «v2»);
                       App Opapp
                         [Var (Long «List» (Short «concat»));
                          App Opapp [App Opapp [Var (Short «rich_list_replicate»); Var (Short «v3»)]; Var (Short «v4»)]]]]))))) -/
def lab_to_target_pad_bytes_v : v :=
  Closure (merge_env from_labProg_env_65 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
              Ident («namespace».Short (implode (lit "v2")))])
          (If
            (App (Test (Compare Leq) IntT)
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))])
            (Ident («namespace».Short (implode (lit "v2"))))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "list_take"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                App ListAppend
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "rich_list_replicate"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v4")))]]]])))))

/- HOL4: from_labProg_env_66 = write «lab_to_target_pad_bytes» lab_to_target_pad_bytes_v from_labProg_env_65 -/
def from_labProg_env_66 : sem_env v :=
  write (implode (lit "lab_to_target_pad_bytes")) lab_to_target_pad_bytes_v from_labProg_env_65

/- HOL4: lab_to_target_pad_section_v =
  Recclosure (merge_env from_labProg_env_66 (merge_env from_labProg_env init_env))
    [(«lab_to_target_pad_section»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v15»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                Mat (Var (Short «v12»))
                  [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «lab_to_target_pad_section»); Var (Short «v13»)]; Var (Short «v11»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Label»)) [Var (Short «v3»); Var (Short «v2»); Lit (IntLit 0)];
                          If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v15»))
                            (App Opapp
                               [App Opapp [Var (Short «lab_to_target_add_nop»); Var (Short «v13»)]; Var (Short «v15»)])]]);
                   (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «lab_to_target_pad_section»); Var (Short «v13»)]; Var (Short «v11»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Asm»))
                            [Var (Short «v6»);
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «lab_to_target_pad_bytes»); Var (Short «v5»)];
                                   Var (Short «v4»)]; Var (Short «v13»)]; Var (Short «v4»)]; Var (Short «v15»)]]);
                   (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «lab_to_target_pad_section»); Var (Short «v13»)]; Var (Short «v11»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Labasm»))
                            [Var (Short «v10»); Var (Short «v9»);
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «lab_to_target_pad_bytes»); Var (Short «v8»)];
                                   Var (Short «v7»)]; Var (Short «v13»)]; Var (Short «v7»)]; Var (Short «v15»)]])])])))]
    «lab_to_target_pad_section» -/
def lab_to_target_pad_section_v : v :=
  Recclosure (merge_env from_labProg_env_66 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_pad_section"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                      Ident («namespace».Short (implode (lit "v15")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Mat (Ident («namespace».Short (implode (lit "v12"))))
                    [(Pcon (some («namespace».Short (implode (lit "Label"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_pad_section"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Label"))))
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                                If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                                  (Ident («namespace».Short (implode (lit "v15"))))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_add_nop"))),
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v15")))])]]),
                      (Pcon (some («namespace».Short (implode (lit "Asm"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_pad_section"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Asm"))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lab_to_target_pad_bytes"))),
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Ident («namespace».Short (implode (lit "v15")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                          [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                            Pvar (implode (lit "v7"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_pad_section"))),
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Labasm"))))
                                  [Ident («namespace».Short (implode (lit "v10"))),
                                    Ident («namespace».Short (implode (lit "v9"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lab_to_target_pad_bytes"))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v15")))]])])])))]
    (implode (lit "lab_to_target_pad_section"))

/- HOL4: from_labProg_env_67 = write «lab_to_target_pad_section» lab_to_target_pad_section_v from_labProg_env_66 -/
def from_labProg_env_67 : sem_env v :=
  write (implode (lit "lab_to_target_pad_section")) lab_to_target_pad_section_v from_labProg_env_66

/- HOL4: lab_to_target_pad_code_v =
  Recclosure (merge_env from_labProg_env_67 (merge_env from_labProg_env init_env))
    [(«lab_to_target_pad_code»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «Section»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Section»))
                      [Var (Short «v3»);
                       App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «lab_to_target_pad_section»); Var (Short «v6»)]; Var (Short «v2»)];
                          Con (SOME (Short «[]»)) []]; Var (Short «v1»)];
                    App Opapp [App Opapp [Var (Short «lab_to_target_pad_code»); Var (Short «v6»)]; Var (Short «v4»)]])])]))]
    «lab_to_target_pad_code» -/
def lab_to_target_pad_code_v : v :=
  Recclosure (merge_env from_labProg_env_67 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_pad_code"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "Section"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Section"))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_pad_section"))),
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_pad_code"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v4")))]])])]))]
    (implode (lit "lab_to_target_pad_code"))

/- HOL4: from_labProg_env_68 = write «lab_to_target_pad_code» lab_to_target_pad_code_v from_labProg_env_67 -/
def from_labProg_env_68 : sem_env v :=
  write (implode (lit "lab_to_target_pad_code")) lab_to_target_pad_code_v from_labProg_env_67

/- HOL4: lab_to_target_line_ok_light_v =
  Closure (merge_env from_labProg_env_68 (merge_env from_labProg_env init_env)) «v20»
    (Fun «v21»
       (Mat (Var (Short «v21»))
          [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Labasm»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
            Mat (Var (Short «v19»))
              [(Pcon (SOME (Short «Jump_2»)) [Pvar «v7»],
                App Opapp
                  [App Opapp
                     [Var (Short «asm_asm_ok»);
                      App Opapp
                        [App Opapp [Var (Short «lab_to_target_lab_inst»); Var (Short «v18»)];
                         Con (SOME (Short «Jump_2»)) [Var (Short «v7»)]]]; Var (Short «v20»)]);
               (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                App Opapp
                  [App Opapp
                     [Var (Short «asm_asm_ok»);
                      App Opapp
                        [App Opapp [Var (Short «lab_to_target_lab_inst»); Var (Short «v18»)];
                         Con (SOME (Short «Jumpcmp_1»))
                           [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]]];
                   Var (Short «v20»)]);
               (Pcon (SOME (Short «Call_1»)) [Pvar «v12»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Locvalue»)) [Pvar «v14»; Pvar «v13»],
                App Opapp
                  [App Opapp
                     [Var (Short «asm_asm_ok»);
                      App Opapp
                        [App Opapp [Var (Short «lab_to_target_lab_inst»); Var (Short «v18»)];
                         Con (SOME (Short «Locvalue»)) [Var (Short «v14»); Var (Short «v13»)]]]; Var (Short «v20»)]);
               (Pcon (SOME (Short «Callffi»)) [Pvar «v15»],
                App Opapp
                  [App Opapp [Var (Short «asm_asm_ok»); Con (SOME (Short «Jump_1»)) [Var (Short «v18»)]];
                   Var (Short «v20»)]);
               (Pcon (SOME (Short «Install»)) [],
                App Opapp
                  [App Opapp [Var (Short «asm_asm_ok»); Con (SOME (Short «Jump_1»)) [Var (Short «v18»)]];
                   Var (Short «v20»)]);
               (Pcon (SOME (Short «Halt»)) [],
                App Opapp
                  [App Opapp [Var (Short «asm_asm_ok»); Con (SOME (Short «Jump_1»)) [Var (Short «v18»)]];
                   Var (Short «v20»)])])])) -/
def lab_to_target_line_ok_light_v : v :=
  Closure (merge_env from_labProg_env_68 (merge_env from_labProg_env init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v21"))
      (Mat (Ident («namespace».Short (implode (lit "v21"))))
        [(Pcon (some («namespace».Short (implode (lit "Label"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "Asm"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "Labasm"))))
              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
                Pvar (implode (lit "v16"))],
            Mat (Ident («namespace».Short (implode (lit "v19"))))
              [(Pcon (some («namespace».Short (implode (lit "Jump_2")))) [Pvar (implode (lit "v7"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_lab_inst"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Con (some («namespace».Short (implode (lit "Jump_2"))))
                                [Ident («namespace».Short (implode (lit "v7")))]]],
                      Ident («namespace».Short (implode (lit "v20")))]),
                (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                      Pvar (implode (lit "v8"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_lab_inst"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Con (some («namespace».Short (implode (lit "Jumpcmp_1"))))
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Ident («namespace».Short (implode (lit "v10"))),
                                  Ident («namespace».Short (implode (lit "v9"))),
                                  Ident («namespace».Short (implode (lit "v8")))]]],
                      Ident («namespace».Short (implode (lit "v20")))]),
                (Pcon (some («namespace».Short (implode (lit "Call_1")))) [Pvar (implode (lit "v12"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_lab_inst"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Con (some («namespace».Short (implode (lit "Locvalue"))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  Ident («namespace».Short (implode (lit "v13")))]]],
                      Ident («namespace».Short (implode (lit "v20")))]),
                (Pcon (some («namespace».Short (implode (lit "Callffi")))) [Pvar (implode (lit "v15"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          Con (some («namespace».Short (implode (lit "Jump_1"))))
                            [Ident («namespace».Short (implode (lit "v18")))]],
                      Ident («namespace».Short (implode (lit "v20")))]),
                (Pcon (some («namespace».Short (implode (lit "Install")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          Con (some («namespace».Short (implode (lit "Jump_1"))))
                            [Ident («namespace».Short (implode (lit "v18")))]],
                      Ident («namespace».Short (implode (lit "v20")))]),
                (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "asm_asm_ok"))),
                          Con (some («namespace».Short (implode (lit "Jump_1"))))
                            [Ident («namespace».Short (implode (lit "v18")))]],
                      Ident («namespace».Short (implode (lit "v20")))])])]))

/- HOL4: from_labProg_env_69 = write «lab_to_target_line_ok_light» lab_to_target_line_ok_light_v from_labProg_env_68 -/
def from_labProg_env_69 : sem_env v :=
  write (implode (lit "lab_to_target_line_ok_light")) lab_to_target_line_ok_light_v from_labProg_env_68

/- HOL4: lab_to_target_sec_ok_light_v =
  Closure (merge_env from_labProg_env_69 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Section»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp
                 [Var (Long «List» (Short «all»));
                  App Opapp [Var (Short «lab_to_target_line_ok_light»); Var (Short «v4»)]]; Var (Short «v2»)])])) -/
def lab_to_target_sec_ok_light_v : v :=
  Closure (merge_env from_labProg_env_69 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Section"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "lab_to_target_line_ok_light"))),
                        Ident («namespace».Short (implode (lit "v4")))]],
                Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_labProg_env_70 = write «lab_to_target_sec_ok_light» lab_to_target_sec_ok_light_v from_labProg_env_69 -/
def from_labProg_env_70 : sem_env v :=
  write (implode (lit "lab_to_target_sec_ok_light")) lab_to_target_sec_ok_light_v from_labProg_env_69

/- HOL4: lab_to_target_remove_labels_loop_v =
  Recclosure (merge_env from_labProg_env_70 (merge_env from_labProg_env init_env))
    [(«lab_to_target_remove_labels_loop»,«v12»,
      Fun «v11»
        (Fun «v15»
           (Fun «v14»
              (Fun «v13»
                 (Fun «v16»
                    (Let (SOME «v10»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «lab_to_target_compute_labels_alt»); Var (Short «v15»)];
                              Var (Short «v16»)]; Var (Short «v14»)])
                       (Let (SOME «v9»)
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «lab_to_target_enc_secs_again»); Var (Short «v15»)];
                                       Var (Short «v10»)]; Var (Short «v13»)];
                                 App Opapp [Var (Short «recordtypeasm_configseldefencode»); Var (Short «v11»)]];
                              Var (Short «v16»)])
                          (Mat (Var (Short «v9»))
                             [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                               If (Var (Short «v7»))
                                 (Let (SOME «v6»)
                                    (App Opapp
                                       [App Opapp [Var (Short «lab_to_target_upd_lab_len»); Var (Short «v15»)];
                                        Var (Short «v8»)])
                                    (Let (SOME «v5»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [Var (Short «lab_to_target_compute_labels_alt»); Var (Short «v15»)];
                                              Var (Short «v6»)]; Var (Short «v14»)])
                                       (Let (SOME «v4»)
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Short «lab_to_target_enc_secs_again»); Var (Short «v15»)];
                                                       Var (Short «v5»)]; Var (Short «v13»)];
                                                 App Opapp
                                                   [Var (Short «recordtypeasm_configseldefencode»); Var (Short «v11»)]];
                                              Var (Short «v6»)])
                                          (Mat (Var (Short «v4»))
                                             [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                               Let (SOME «v1»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [Var (Short «lab_to_target_pad_code»);
                                                        App Opapp
                                                          [App Opapp
                                                             [Var (Short «recordtypeasm_configseldefencode»);
                                                              Var (Short «v11»)];
                                                           Con (SOME (Short «Inst»)) [Con (SOME (Short «Skip»)) []]]];
                                                     Var (Short «v3»)])
                                                 (If
                                                    (Log Andalso
                                                       (Log Andalso (Var (Short «v2»))
                                                          (App Opapp
                                                             [App Opapp
                                                                [Var (Long «List» (Short «all»));
                                                                 App Opapp
                                                                   [Var (Short «lab_to_target_sec_ok_light»);
                                                                    Var (Short «v11»)]]; Var (Short «v1»)]))
                                                       (App Opapp
                                                          [App Opapp
                                                             [Var (Short «lab_to_target_zero_labs_acc_exist»);
                                                              Var (Short «v5»)]; Var (Short «v1»)]))
                                                    (Con (SOME (Short «Some»))
                                                       [Con NONE [Var (Short «v1»); Var (Short «v5»)]])
                                                    (Con (SOME (Short «None»)) [])))]))))
                                 (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)])
                                    (Con (SOME (Short «None»)) [])
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «lab_to_target_remove_labels_loop»);
                                                       Let (SOME «k»)
                                                         (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                                         (If
                                                            (App (Test (Compare Lt) IntT)
                                                               [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                            (Var (Short «k»)))]; Var (Short «v11»)]; Var (Short «v15»)];
                                              Var (Short «v14»)]; Var (Short «v13»)]; Var (Short «v8»)])))]))))))))]
    «lab_to_target_remove_labels_loop» -/
def lab_to_target_remove_labels_loop_v : v :=
  Recclosure (merge_env from_labProg_env_70 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_remove_labels_loop"), implode (lit "v12"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v14"))
              (Fun (implode (lit "v13"))
                (Fun (implode (lit "v16"))
                  (Let (some (implode (lit "v10")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "lab_to_target_compute_labels_alt"))),
                                Ident («namespace».Short (implode (lit "v15")))],
                            Ident («namespace».Short (implode (lit "v16")))],
                        Ident («namespace».Short (implode (lit "v14")))])
                    (Let (some (implode (lit "v9")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_enc_secs_again"))),
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v13")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefencode"))),
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          Ident («namespace».Short (implode (lit "v16")))])
                      (Mat (Ident («namespace».Short (implode (lit "v9"))))
                        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            If (Ident («namespace».Short (implode (lit "v7"))))
                              (Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "lab_to_target_upd_lab_len"))),
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Ident («namespace».Short (implode (lit "v8")))])
                                (Let (some (implode (lit "v5")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "lab_to_target_compute_labels_alt"))),
                                              Ident («namespace».Short (implode (lit "v15")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v14")))])
                                  (Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "lab_to_target_enc_secs_again"))),
                                                        Ident («namespace».Short (implode (lit "v15")))],
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "recordtypeasm_configseldefencode"))),
                                                Ident («namespace».Short (implode (lit "v11")))]],
                                        Ident («namespace».Short (implode (lit "v6")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v4"))))
                                      [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                          Let (some (implode (lit "v1")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "lab_to_target_pad_code"))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "recordtypeasm_configseldefencode"))),
                                                            Ident («namespace».Short (implode (lit "v11")))],
                                                        Con (some («namespace».Short (implode (lit "Inst"))))
                                                          [Con (some («namespace».Short (implode (lit "Skip")))) []]]],
                                                Ident («namespace».Short (implode (lit "v3")))])
                                            (If
                                              (Log Andalso
                                                (Log Andalso (Ident («namespace».Short (implode (lit "v2"))))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "all")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "lab_to_target_sec_ok_light"))),
                                                              Ident («namespace».Short (implode (lit "v11")))]],
                                                      Ident («namespace».Short (implode (lit "v1")))]))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "lab_to_target_zero_labs_acc_exist"))),
                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                    Ident («namespace».Short (implode (lit "v1")))]))
                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Ident («namespace».Short (implode (lit "v5")))]])
                                              (Con (some («namespace».Short (implode (lit "None")))) [])))]))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                                (Con (some («namespace».Short (implode (lit "None")))) [])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "lab_to_target_remove_labels_loop"))),
                                                        Let (some (implode (lit "k")))
                                                          (App (Arith ast.Sub IntT)
                                                            [Ident («namespace».Short (implode (lit "v12"))),
                                                              Lit (IntLit (int_of_num 1))])
                                                          (If
                                                            (App (Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Lit (IntLit (int_of_num 0)))
                                                            (Ident («namespace».Short (implode (lit "k")))))],
                                                    Ident («namespace».Short (implode (lit "v11")))],
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v8")))])))]))))))))]
    (implode (lit "lab_to_target_remove_labels_loop"))

/- HOL4: from_labProg_env_71 =
  write «lab_to_target_remove_labels_loop» lab_to_target_remove_labels_loop_v from_labProg_env_70 -/
def from_labProg_env_71 : sem_env v :=
  write (implode (lit "lab_to_target_remove_labels_loop")) lab_to_target_remove_labels_loop_v from_labProg_env_70

/- HOL4: from_labprog_remove_labels_hash_v =
  Closure (merge_env from_labProg_env_71 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v1»
       (Fun «v6»
          (Fun «v5»
             (Fun «v2»
                (Fun «v3»
                   (Fun «v7»
                      (App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «lab_to_target_remove_labels_loop»); Var (Short «v4»)];
                                      Var (Short «v1»)]; Var (Short «v6»)]; Var (Short «v5»)]; Var (Short «v2»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «monadic_enc64_enc_secs_64»);
                                   App Opapp [Var (Short «recordtypeasm_configseldefencode»); Var (Short «v1»)]];
                                Var (Short «v3»)]; Var (Short «v7»)]]))))))) -/
def from_labprog_remove_labels_hash_v : v :=
  Closure (merge_env from_labProg_env_71 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v5"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v3"))
              (Fun (implode (lit "v7"))
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "lab_to_target_remove_labels_loop"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "monadic_enc64_enc_secs_64"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeasm_configseldefencode"))),
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v7")))]])))))))

/- HOL4: from_labProg_env_72 =
  write «from_labprog_remove_labels_hash» from_labprog_remove_labels_hash_v from_labProg_env_71 -/
def from_labProg_env_72 : sem_env v :=
  write (implode (lit "from_labprog_remove_labels_hash")) from_labprog_remove_labels_hash_v from_labProg_env_71

/- HOL4: lab_to_target_get_memop_info_v =
  Closure (merge_env from_labProg_env_72 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Load»)) [],Con NONE [Con (SOME (Short «Mappedread»)) []; Lit (Word8 0w)]);
        (Pcon (SOME (Short «Load8»)) [],Con NONE [Con (SOME (Short «Mappedread»)) []; Lit (Word8 1w)]);
        (Pcon (SOME (Short «Load16»)) [],Con NONE [Con (SOME (Short «Mappedread»)) []; Lit (Word8 2w)]);
        (Pcon (SOME (Short «Load32»)) [],Con NONE [Con (SOME (Short «Mappedread»)) []; Lit (Word8 4w)]);
        (Pcon (SOME (Short «Store»)) [],Con NONE [Con (SOME (Short «Mappedwrite»)) []; Lit (Word8 0w)]);
        (Pcon (SOME (Short «Store8»)) [],Con NONE [Con (SOME (Short «Mappedwrite»)) []; Lit (Word8 1w)]);
        (Pcon (SOME (Short «Store16»)) [],Con NONE [Con (SOME (Short «Mappedwrite»)) []; Lit (Word8 2w)]);
        (Pcon (SOME (Short «Store32»)) [],Con NONE [Con (SOME (Short «Mappedwrite»)) []; Lit (Word8 4w)])]) -/
def lab_to_target_get_memop_info_v : v :=
  Closure (merge_env from_labProg_env_72 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedread")))) [], Lit (Word8 (n2w 0))]),
        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedread")))) [], Lit (Word8 (n2w 1))]),
        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedread")))) [], Lit (Word8 (n2w 2))]),
        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedread")))) [], Lit (Word8 (n2w 4))]),
        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedwrite")))) [], Lit (Word8 (n2w 0))]),
        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedwrite")))) [], Lit (Word8 (n2w 1))]),
        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedwrite")))) [], Lit (Word8 (n2w 2))]),
        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
          Con none [Con (some («namespace».Short (implode (lit "Mappedwrite")))) [], Lit (Word8 (n2w 4))])])

/- HOL4: from_labProg_env_73 = write «lab_to_target_get_memop_info» lab_to_target_get_memop_info_v from_labProg_env_72 -/
def from_labProg_env_73 : sem_env v :=
  write (implode (lit "lab_to_target_get_memop_info")) lab_to_target_get_memop_info_v from_labProg_env_72

/- HOL4: from_labProg_env_74 =
  write_cons «Recordtypeshmem_info_num» (6,TypeStamp «Recordtypeshmem_info_num» 112 0) from_labProg_env_73 -/
def from_labProg_env_74 : sem_env v :=
  write_cons (implode (lit "Recordtypeshmem_info_num")) (6, TypeStamp (implode (lit "Recordtypeshmem_info_num")) 112 0)
    from_labProg_env_73

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefentry_pc_v =
  Closure (merge_env from_labProg_env_74 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefentry_pc_v : v :=
  Closure (merge_env from_labProg_env_74 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_75 =
  write «lab_to_target_recordtypeshmem_info_numseldefentry_pc» lab_to_target_recordtypeshmem_info_numseldefentry_pc_v
    from_labProg_env_74 -/
def from_labProg_env_75 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefentry_pc"))
    lab_to_target_recordtypeshmem_info_numseldefentry_pc_v from_labProg_env_74

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefnbytes_v =
  Closure (merge_env from_labProg_env_75 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefnbytes_v : v :=
  Closure (merge_env from_labProg_env_75 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_76 =
  write «lab_to_target_recordtypeshmem_info_numseldefnbytes» lab_to_target_recordtypeshmem_info_numseldefnbytes_v
    from_labProg_env_75 -/
def from_labProg_env_76 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefnbytes"))
    lab_to_target_recordtypeshmem_info_numseldefnbytes_v from_labProg_env_75

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v =
  Closure (merge_env from_labProg_env_76 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v : v :=
  Closure (merge_env from_labProg_env_76 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_77 =
  write «lab_to_target_recordtypeshmem_info_numseldefaddr_reg» lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v
    from_labProg_env_76 -/
def from_labProg_env_77 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefaddr_reg"))
    lab_to_target_recordtypeshmem_info_numseldefaddr_reg_v from_labProg_env_76

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefaddr_off_v =
  Closure (merge_env from_labProg_env_77 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefaddr_off_v : v :=
  Closure (merge_env from_labProg_env_77 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_78 =
  write «lab_to_target_recordtypeshmem_info_numseldefaddr_off» lab_to_target_recordtypeshmem_info_numseldefaddr_off_v
    from_labProg_env_77 -/
def from_labProg_env_78 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefaddr_off"))
    lab_to_target_recordtypeshmem_info_numseldefaddr_off_v from_labProg_env_77

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefreg_v =
  Closure (merge_env from_labProg_env_78 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefreg_v : v :=
  Closure (merge_env from_labProg_env_78 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_79 =
  write «lab_to_target_recordtypeshmem_info_numseldefreg» lab_to_target_recordtypeshmem_info_numseldefreg_v
    from_labProg_env_78 -/
def from_labProg_env_79 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefreg"))
    lab_to_target_recordtypeshmem_info_numseldefreg_v from_labProg_env_78

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefexit_pc_v =
  Closure (merge_env from_labProg_env_79 (merge_env from_labProg_env init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
           [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def lab_to_target_recordtypeshmem_info_numseldefexit_pc_v : v :=
  Closure (merge_env from_labProg_env_79 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_80 =
  write «lab_to_target_recordtypeshmem_info_numseldefexit_pc» lab_to_target_recordtypeshmem_info_numseldefexit_pc_v
    from_labProg_env_79 -/
def from_labProg_env_80 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefexit_pc"))
    lab_to_target_recordtypeshmem_info_numseldefexit_pc_v from_labProg_env_79

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v =
  Closure (merge_env from_labProg_env_80 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v : v :=
  Closure (merge_env from_labProg_env_80 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_81 =
  write «lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd»
    lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v from_labProg_env_80 -/
def from_labProg_env_81 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefentry_pc_fupd_v from_labProg_env_80

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v =
  Closure (merge_env from_labProg_env_81 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [Var (Short «v6»); App Opapp [Var (Short «v7»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v : v :=
  Closure (merge_env from_labProg_env_81 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_82 =
  write «lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd»
    lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v from_labProg_env_81 -/
def from_labProg_env_82 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefnbytes_fupd_v from_labProg_env_81

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v =
  Closure (merge_env from_labProg_env_82 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v : v :=
  Closure (merge_env from_labProg_env_82 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_83 =
  write «lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd»
    lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v from_labProg_env_82 -/
def from_labProg_env_83 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefaddr_reg_fupd_v from_labProg_env_82

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v =
  Closure (merge_env from_labProg_env_83 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v7»); Var (Short «v3»)];
               Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v : v :=
  Closure (merge_env from_labProg_env_83 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_84 =
  write «lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd»
    lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v from_labProg_env_83 -/
def from_labProg_env_84 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefaddr_off_fupd_v from_labProg_env_83

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v =
  Closure (merge_env from_labProg_env_84 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v7»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v : v :=
  Closure (merge_env from_labProg_env_84 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_85 =
  write «lab_to_target_recordtypeshmem_info_numseldefreg_fupd» lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v
    from_labProg_env_84 -/
def from_labProg_env_85 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefreg_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefreg_fupd_v from_labProg_env_84

/- HOL4: lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v =
  Closure (merge_env from_labProg_env_85 (merge_env from_labProg_env init_env)) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Recordtypeshmem_info_num»))
              [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeshmem_info_num»))
              [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v7»); Var (Short «v1»)]])])) -/
def lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v : v :=
  Closure (merge_env from_labProg_env_85 (merge_env from_labProg_env init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeshmem_info_num"))))
              [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_86 =
  write «lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd»
    lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v from_labProg_env_85 -/
def from_labProg_env_86 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd"))
    lab_to_target_recordtypeshmem_info_numseldefexit_pc_fupd_v from_labProg_env_85

/- HOL4: lab_to_target_get_shmem_info_v =
  Recclosure (merge_env from_labProg_env_86 (merge_env from_labProg_env init_env))
    [(«lab_to_target_get_shmem_info»,«v29»,
      Fun «v30»
        (Fun «v31»
           (Fun «v32»
              (Mat (Var (Short «v29»))
                 [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v31»); Var (Short «v32»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                   Mat (Var (Short «v28»))
                     [(Pcon (SOME (Short «Section»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                       Mat (Var (Short «v25»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «lab_to_target_get_shmem_info»); Var (Short «v27»)];
                                    Var (Short «v30»)]; Var (Short «v31»)]; Var (Short «v32»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
                           Mat (Var (Short «v23»))
                             [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «lab_to_target_get_shmem_info»);
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Short «Section»))
                                                [Var (Short «v26»); Var (Short «v22»); Var (Short «v24»)];
                                              Var (Short «v27»)]]; Var (Short «v30»)]; Var (Short «v31»)];
                                  Var (Short «v32»)]);
                              (Pcon (SOME (Short «Asm»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v17»))
                                 [(Pcon (SOME (Short «Asmi»)) [Pvar «v4»],
                                   App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «lab_to_target_get_shmem_info»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Section»))
                                                    [Var (Short «v26»); Var (Short «v22»); Var (Short «v24»)];
                                                  Var (Short «v27»)]];
                                            App (Arith Add IntT)
                                              [Var (Short «v30»);
                                               App Opapp [Var (Long «List» (Short «length»)); Var (Short «v16»)]]];
                                         Var (Short «v31»)]; Var (Short «v32»)]);
                                  (Pcon (SOME (Short «Sharemem»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                                   Let (SOME «v11»)
                                     (App Opapp [Var (Short «lab_to_target_get_memop_info»); Var (Short «v14»)])
                                     (Mat (Var (Short «v11»))
                                        [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                          App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «lab_to_target_get_shmem_info»);
                                                      Con (SOME (Short «::»))
                                                        [Con (SOME (Short «Section»))
                                                           [Var (Short «v26»); Var (Short «v22»); Var (Short «v24»)];
                                                         Var (Short «v27»)]];
                                                   App (Arith Add IntT)
                                                     [Var (Short «v30»);
                                                      App Opapp [Var (Long «List» (Short «length»)); Var (Short «v16»)]]];
                                                App ListAppend
                                                  [Var (Short «v31»);
                                                   Con (SOME (Short «::»))
                                                     [Con (SOME (Short «Sharedmem»)) [Var (Short «v10»)];
                                                      Con (SOME (Short «[]»)) []]]];
                                             App ListAppend
                                               [Var (Short «v32»);
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Short «Recordtypeshmem_info_num»))
                                                     [Var (Short «v30»); Var (Short «v9»);
                                                      Mat (Var (Short «v12»))
                                                        [(Pcon (SOME (Short «Addr»)) [Pvar «v6»; Pvar «v5»],
                                                          Var (Short «v6»))];
                                                      Mat (Var (Short «v12»))
                                                        [(Pcon (SOME (Short «Addr»)) [Pvar «v8»; Pvar «v7»],
                                                          Var (Short «v7»))]; Var (Short «v13»);
                                                      App (Arith Add IntT)
                                                        [Var (Short «v30»);
                                                         App Opapp
                                                           [Var (Long «List» (Short «length»)); Var (Short «v16»)]]];
                                                   Con (SOME (Short «[]»)) []]]])]))]);
                              (Pcon (SOME (Short «Labasm»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [Var (Short «lab_to_target_get_shmem_info»);
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Short «Section»))
                                                [Var (Short «v26»); Var (Short «v22»); Var (Short «v24»)];
                                              Var (Short «v27»)]];
                                        App (Arith Add IntT)
                                          [Var (Short «v30»);
                                           App Opapp [Var (Long «List» (Short «length»)); Var (Short «v19»)]]];
                                     Var (Short «v31»)]; Var (Short «v32»)])])])])]))))] «lab_to_target_get_shmem_info» -/
def lab_to_target_get_shmem_info_v : v :=
  Recclosure (merge_env from_labProg_env_86 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_get_shmem_info"), implode (lit "v29"),
        Fun (implode (lit "v30"))
          (Fun (implode (lit "v31"))
            (Fun (implode (lit "v32"))
              (Mat (Ident («namespace».Short (implode (lit "v29"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v31"))),
                        Ident («namespace».Short (implode (lit "v32")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                    Mat (Ident («namespace».Short (implode (lit "v28"))))
                      [(Pcon (some («namespace».Short (implode (lit "Section"))))
                            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                          Mat (Ident («namespace».Short (implode (lit "v25"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "lab_to_target_get_shmem_info"))),
                                                Ident («namespace».Short (implode (lit "v27")))],
                                            Ident («namespace».Short (implode (lit "v30")))],
                                        Ident («namespace».Short (implode (lit "v31")))],
                                    Ident («namespace».Short (implode (lit "v32")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                Mat (Ident («namespace».Short (implode (lit "v23"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Label"))))
                                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                                          Pvar (implode (lit "v1"))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "lab_to_target_get_shmem_info"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Section"))))
                                                            [Ident («namespace».Short (implode (lit "v26"))),
                                                              Ident («namespace».Short (implode (lit "v22"))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Ident («namespace».Short (implode (lit "v27")))]],
                                                  Ident («namespace».Short (implode (lit "v30")))],
                                              Ident («namespace».Short (implode (lit "v31")))],
                                          Ident («namespace».Short (implode (lit "v32")))]),
                                    (Pcon (some («namespace».Short (implode (lit "Asm"))))
                                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                                          Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Asmi"))))
                                              [Pvar (implode (lit "v4"))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "lab_to_target_get_shmem_info"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Section"))))
                                                                  [Ident («namespace».Short (implode (lit "v26"))),
                                                                    Ident («namespace».Short (implode (lit "v22"))),
                                                                    Ident («namespace».Short (implode (lit "v24")))],
                                                                Ident («namespace».Short (implode (lit "v27")))]],
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v30"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v16")))]]],
                                                    Ident («namespace».Short (implode (lit "v31")))],
                                                Ident («namespace».Short (implode (lit "v32")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Sharemem"))))
                                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                                                Pvar (implode (lit "v12"))],
                                            Let (some (implode (lit "v11")))
                                              (App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "lab_to_target_get_memop_info"))),
                                                  Ident («namespace».Short (implode (lit "v14")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "lab_to_target_get_shmem_info"))),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short
                                                                              (implode (lit "Section"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v26"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v22"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v24")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v27")))]],
                                                                App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v30"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short
                                                                              (implode (lit "length")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v16")))]]],
                                                            App ListAppend
                                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Sharedmem"))))
                                                                      [Ident («namespace».Short (implode (lit "v10")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        App ListAppend
                                                          [Ident («namespace».Short (implode (lit "v32"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Short
                                                                      (implode (lit "Recordtypeshmem_info_num"))))
                                                                  [Ident («namespace».Short (implode (lit "v30"))),
                                                                    Ident («namespace».Short (implode (lit "v9"))),
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v12"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Addr"))))
                                                                            [Pvar (implode (lit "v6")),
                                                                              Pvar (implode (lit "v5"))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v6"))))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v12"))))
                                                                      [(Pcon
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Addr"))))
                                                                            [Pvar (implode (lit "v8")),
                                                                              Pvar (implode (lit "v7"))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v7"))))],
                                                                    Ident («namespace».Short (implode (lit "v13"))),
                                                                    App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v30"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Long (implode (lit "List"))
                                                                                («namespace».Short
                                                                                  (implode (lit "length")))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v16")))]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]])]))]),
                                    (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                                          Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "lab_to_target_get_shmem_info"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Section"))))
                                                            [Ident («namespace».Short (implode (lit "v26"))),
                                                              Ident («namespace».Short (implode (lit "v22"))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Ident («namespace».Short (implode (lit "v27")))]],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v30"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v19")))]]],
                                              Ident («namespace».Short (implode (lit "v31")))],
                                          Ident («namespace».Short (implode (lit "v32")))])])])])]))))]
    (implode (lit "lab_to_target_get_shmem_info"))

/- HOL4: from_labProg_env_87 = write «lab_to_target_get_shmem_info» lab_to_target_get_shmem_info_v from_labProg_env_86 -/
def from_labProg_env_87 : sem_env v :=
  write (implode (lit "lab_to_target_get_shmem_info")) lab_to_target_get_shmem_info_v from_labProg_env_86

/- HOL4: from_labProg_env_88 = write_cons «Recordtypeconfig» (7,TypeStamp «Recordtypeconfig» 113 0) from_labProg_env_87 -/
def from_labProg_env_88 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig")) (7, TypeStamp (implode (lit "Recordtypeconfig")) 113 0)
    from_labProg_env_87

/- HOL4: lab_to_target_recordtypeconfigseldeflabels_v =
  Closure (merge_env from_labProg_env_88 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def lab_to_target_recordtypeconfigseldeflabels_v : v :=
  Closure (merge_env from_labProg_env_88 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: from_labProg_env_89 =
  write «lab_to_target_recordtypeconfigseldeflabels» lab_to_target_recordtypeconfigseldeflabels_v from_labProg_env_88 -/
def from_labProg_env_89 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldeflabels")) lab_to_target_recordtypeconfigseldeflabels_v
    from_labProg_env_88

/- HOL4: lab_to_target_recordtypeconfigseldefsec_pos_len_v =
  Closure (merge_env from_labProg_env_89 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def lab_to_target_recordtypeconfigseldefsec_pos_len_v : v :=
  Closure (merge_env from_labProg_env_89 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_90 =
  write «lab_to_target_recordtypeconfigseldefsec_pos_len» lab_to_target_recordtypeconfigseldefsec_pos_len_v
    from_labProg_env_89 -/
def from_labProg_env_90 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefsec_pos_len"))
    lab_to_target_recordtypeconfigseldefsec_pos_len_v from_labProg_env_89

/- HOL4: lab_to_target_recordtypeconfigseldefpos_v =
  Closure (merge_env from_labProg_env_90 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def lab_to_target_recordtypeconfigseldefpos_v : v :=
  Closure (merge_env from_labProg_env_90 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_91 =
  write «lab_to_target_recordtypeconfigseldefpos» lab_to_target_recordtypeconfigseldefpos_v from_labProg_env_90 -/
def from_labProg_env_91 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefpos")) lab_to_target_recordtypeconfigseldefpos_v
    from_labProg_env_90

/- HOL4: lab_to_target_recordtypeconfigseldefinit_clock_v =
  Closure (merge_env from_labProg_env_91 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def lab_to_target_recordtypeconfigseldefinit_clock_v : v :=
  Closure (merge_env from_labProg_env_91 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_92 =
  write «lab_to_target_recordtypeconfigseldefinit_clock» lab_to_target_recordtypeconfigseldefinit_clock_v
    from_labProg_env_91 -/
def from_labProg_env_92 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefinit_clock"))
    lab_to_target_recordtypeconfigseldefinit_clock_v from_labProg_env_91

/- HOL4: lab_to_target_recordtypeconfigseldefffi_names_v =
  Closure (merge_env from_labProg_env_92 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def lab_to_target_recordtypeconfigseldefffi_names_v : v :=
  Closure (merge_env from_labProg_env_92 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_93 =
  write «lab_to_target_recordtypeconfigseldefffi_names» lab_to_target_recordtypeconfigseldefffi_names_v
    from_labProg_env_92 -/
def from_labProg_env_93 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefffi_names")) lab_to_target_recordtypeconfigseldefffi_names_v
    from_labProg_env_92

/- HOL4: lab_to_target_recordtypeconfigseldefshmem_extra_v =
  Closure (merge_env from_labProg_env_93 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def lab_to_target_recordtypeconfigseldefshmem_extra_v : v :=
  Closure (merge_env from_labProg_env_93 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_94 =
  write «lab_to_target_recordtypeconfigseldefshmem_extra» lab_to_target_recordtypeconfigseldefshmem_extra_v
    from_labProg_env_93 -/
def from_labProg_env_94 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefshmem_extra"))
    lab_to_target_recordtypeconfigseldefshmem_extra_v from_labProg_env_93

/- HOL4: lab_to_target_recordtypeconfigseldefhash_size_v =
  Closure (merge_env from_labProg_env_94 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def lab_to_target_recordtypeconfigseldefhash_size_v : v :=
  Closure (merge_env from_labProg_env_94 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_95 =
  write «lab_to_target_recordtypeconfigseldefhash_size» lab_to_target_recordtypeconfigseldefhash_size_v
    from_labProg_env_94 -/
def from_labProg_env_95 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefhash_size")) lab_to_target_recordtypeconfigseldefhash_size_v
    from_labProg_env_94

/- HOL4: lab_to_target_recordtypeconfigseldeflabels_fupd_v =
  Closure (merge_env from_labProg_env_95 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [App Opapp [Var (Short «v8»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldeflabels_fupd_v : v :=
  Closure (merge_env from_labProg_env_95 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_96 =
  write «lab_to_target_recordtypeconfigseldeflabels_fupd» lab_to_target_recordtypeconfigseldeflabels_fupd_v
    from_labProg_env_95 -/
def from_labProg_env_96 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldeflabels_fupd"))
    lab_to_target_recordtypeconfigseldeflabels_fupd_v from_labProg_env_95

/- HOL4: lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v =
  Closure (merge_env from_labProg_env_96 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); App Opapp [Var (Short «v8»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v : v :=
  Closure (merge_env from_labProg_env_96 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_97 =
  write «lab_to_target_recordtypeconfigseldefsec_pos_len_fupd» lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v
    from_labProg_env_96 -/
def from_labProg_env_97 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefsec_pos_len_fupd"))
    lab_to_target_recordtypeconfigseldefsec_pos_len_fupd_v from_labProg_env_96

/- HOL4: lab_to_target_recordtypeconfigseldefpos_fupd_v =
  Closure (merge_env from_labProg_env_97 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); Var (Short «v6»); App Opapp [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldefpos_fupd_v : v :=
  Closure (merge_env from_labProg_env_97 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_98 =
  write «lab_to_target_recordtypeconfigseldefpos_fupd» lab_to_target_recordtypeconfigseldefpos_fupd_v
    from_labProg_env_97 -/
def from_labProg_env_98 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefpos_fupd")) lab_to_target_recordtypeconfigseldefpos_fupd_v
    from_labProg_env_97

/- HOL4: lab_to_target_recordtypeconfigseldefinit_clock_fupd_v =
  Closure (merge_env from_labProg_env_98 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v8»); Var (Short «v4»)];
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldefinit_clock_fupd_v : v :=
  Closure (merge_env from_labProg_env_98 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_99 =
  write «lab_to_target_recordtypeconfigseldefinit_clock_fupd» lab_to_target_recordtypeconfigseldefinit_clock_fupd_v
    from_labProg_env_98 -/
def from_labProg_env_99 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefinit_clock_fupd"))
    lab_to_target_recordtypeconfigseldefinit_clock_fupd_v from_labProg_env_98

/- HOL4: lab_to_target_recordtypeconfigseldefffi_names_fupd_v =
  Closure (merge_env from_labProg_env_99 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               App Opapp [Var (Short «v8»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldefffi_names_fupd_v : v :=
  Closure (merge_env from_labProg_env_99 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_100 =
  write «lab_to_target_recordtypeconfigseldefffi_names_fupd» lab_to_target_recordtypeconfigseldefffi_names_fupd_v
    from_labProg_env_99 -/
def from_labProg_env_100 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefffi_names_fupd"))
    lab_to_target_recordtypeconfigseldefffi_names_fupd_v from_labProg_env_99

/- HOL4: lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v =
  Closure (merge_env from_labProg_env_100 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v8»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v : v :=
  Closure (merge_env from_labProg_env_100 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_101 =
  write «lab_to_target_recordtypeconfigseldefshmem_extra_fupd» lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v
    from_labProg_env_100 -/
def from_labProg_env_101 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefshmem_extra_fupd"))
    lab_to_target_recordtypeconfigseldefshmem_extra_fupd_v from_labProg_env_100

/- HOL4: lab_to_target_recordtypeconfigseldefhash_size_fupd_v =
  Closure (merge_env from_labProg_env_101 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); App Opapp [Var (Short «v8»); Var (Short «v1»)]])])) -/
def lab_to_target_recordtypeconfigseldefhash_size_fupd_v : v :=
  Closure (merge_env from_labProg_env_101 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_102 =
  write «lab_to_target_recordtypeconfigseldefhash_size_fupd» lab_to_target_recordtypeconfigseldefhash_size_fupd_v
    from_labProg_env_101 -/
def from_labProg_env_102 : sem_env v :=
  write (implode (lit "lab_to_target_recordtypeconfigseldefhash_size_fupd"))
    lab_to_target_recordtypeconfigseldefhash_size_fupd_v from_labProg_env_101

/- HOL4: lab_to_target_list_add_if_fresh_v =
  Recclosure (merge_env from_labProg_env_102 (merge_env from_labProg_env init_env))
    [(«lab_to_target_list_add_if_fresh»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Equality [Var (Short «v3»); Var (Short «v2»)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp
                     [App Opapp [Var (Short «lab_to_target_list_add_if_fresh»); Var (Short «v3»)]; Var (Short «v1»)]]))]))]
    «lab_to_target_list_add_if_fresh» -/
def lab_to_target_list_add_if_fresh_v : v :=
  Recclosure (merge_env from_labProg_env_102 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_list_add_if_fresh"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_list_add_if_fresh"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v1")))]]))]))]
    (implode (lit "lab_to_target_list_add_if_fresh"))

/- HOL4: from_labProg_env_103 =
  write «lab_to_target_list_add_if_fresh» lab_to_target_list_add_if_fresh_v from_labProg_env_102 -/
def from_labProg_env_103 : sem_env v :=
  write (implode (lit "lab_to_target_list_add_if_fresh")) lab_to_target_list_add_if_fresh_v from_labProg_env_102

/- HOL4: lab_to_target_find_ffi_names_v =
  Recclosure (merge_env from_labProg_env_103 (merge_env from_labProg_env init_env))
    [(«lab_to_target_find_ffi_names»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v26»; Pvar «v25»],
          Mat (Var (Short «v26»))
            [(Pcon (SOME (Short «Section»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
              Mat (Var (Short «v23»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «lab_to_target_find_ffi_names»); Var (Short «v25»)]);
                 (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                  Mat (Var (Short «v21»))
                    [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                      App Opapp
                        [Var (Short «lab_to_target_find_ffi_names»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                            Var (Short «v25»)]]);
                     (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                      App Opapp
                        [Var (Short «lab_to_target_find_ffi_names»);
                         Con (SOME (Short «::»))
                           [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                            Var (Short «v25»)]]);
                     (Pcon (SOME (Short «Labasm»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                      Mat (Var (Short «v19»))
                        [(Pcon (SOME (Short «Jump_2»)) [Pvar «v7»],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]]);
                         (Pcon (SOME (Short «Jumpcmp_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]]);
                         (Pcon (SOME (Short «Call_1»)) [Pvar «v12»],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]]);
                         (Pcon (SOME (Short «Locvalue»)) [Pvar «v14»; Pvar «v13»],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]]);
                         (Pcon (SOME (Short «Callffi»)) [Pvar «v15»],
                          App Opapp
                            [App Opapp
                               [Var (Short «lab_to_target_list_add_if_fresh»);
                                Con (SOME (Short «Extcall»)) [Var (Short «v15»)]];
                             App Opapp
                               [Var (Short «lab_to_target_find_ffi_names»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Section»))
                                     [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)]; Var (Short «v25»)]]]);
                         (Pcon (SOME (Short «Install»)) [],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]]);
                         (Pcon (SOME (Short «Halt»)) [],
                          App Opapp
                            [Var (Short «lab_to_target_find_ffi_names»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Section»)) [Var (Short «v24»); Var (Short «v20»); Var (Short «v22»)];
                                Var (Short «v25»)]])])])])])])] «lab_to_target_find_ffi_names» -/
def lab_to_target_find_ffi_names_v : v :=
  Recclosure (merge_env from_labProg_env_103 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_find_ffi_names"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Mat (Ident («namespace».Short (implode (lit "v26"))))
                [(Pcon (some («namespace».Short (implode (lit "Section"))))
                      [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    Mat (Ident («namespace».Short (implode (lit "v23"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                              Ident («namespace».Short (implode (lit "v25")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                          Mat (Ident («namespace».Short (implode (lit "v21"))))
                            [(Pcon (some («namespace».Short (implode (lit "Label"))))
                                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Section"))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Ident («namespace».Short (implode (lit "v25")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Asm"))))
                                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con (some («namespace».Short (implode (lit "Section"))))
                                          [Ident («namespace».Short (implode (lit "v24"))),
                                            Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v22")))],
                                        Ident («namespace».Short (implode (lit "v25")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
                                    Pvar (implode (lit "v16"))],
                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon (some («namespace».Short (implode (lit "Jump_2"))))
                                        [Pvar (implode (lit "v7"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Jumpcmp_1"))))
                                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                                          Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                                        [Pvar (implode (lit "v12"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Callffi"))))
                                        [Pvar (implode (lit "v15"))],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "lab_to_target_list_add_if_fresh"))),
                                              Con (some («namespace».Short (implode (lit "Extcall"))))
                                                [Ident («namespace».Short (implode (lit "v15")))]],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Section"))))
                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                      Ident («namespace».Short (implode (lit "v20"))),
                                                      Ident («namespace».Short (implode (lit "v22")))],
                                                  Ident («namespace».Short (implode (lit "v25")))]]]),
                                    (Pcon (some («namespace».Short (implode (lit "Install")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]]),
                                    (Pcon (some («namespace».Short (implode (lit "Halt")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Section"))))
                                                [Ident («namespace».Short (implode (lit "v24"))),
                                                  Ident («namespace».Short (implode (lit "v20"))),
                                                  Ident («namespace».Short (implode (lit "v22")))],
                                              Ident («namespace».Short (implode (lit "v25")))]])])])])])])]
    (implode (lit "lab_to_target_find_ffi_names"))

/- HOL4: from_labProg_env_104 = write «lab_to_target_find_ffi_names» lab_to_target_find_ffi_names_v from_labProg_env_103 -/
def from_labProg_env_104 : sem_env v :=
  write (implode (lit "lab_to_target_find_ffi_names")) lab_to_target_find_ffi_names_v from_labProg_env_103

/- HOL4: misc_list_subset_v =
  Closure (merge_env from_labProg_env_104 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «all»));
              Fun «v1» (App Opapp [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)]; Var (Short «v3»)])];
           Var (Short «v2»)])) -/
def misc_list_subset_v : v :=
  Closure (merge_env from_labProg_env_104 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
              Fun (implode (lit "v1"))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v3")))])],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_labProg_env_105 = write «misc_list_subset» misc_list_subset_v from_labProg_env_104 -/
def from_labProg_env_105 : sem_env v :=
  write (implode (lit "misc_list_subset")) misc_list_subset_v from_labProg_env_104

/- HOL4: lab_to_target_line_bytes_v =
  Closure (merge_env from_labProg_env_105 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Var (Short «v5»));
        (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],Var (Short «v8»))]) -/
def lab_to_target_line_bytes_v : v :=
  Closure (merge_env from_labProg_env_105 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Label"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Asm"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Ident («namespace».Short (implode (lit "v5")))),
        (Pcon (some («namespace».Short (implode (lit "Labasm"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: from_labProg_env_106 = write «lab_to_target_line_bytes» lab_to_target_line_bytes_v from_labProg_env_105 -/
def from_labProg_env_106 : sem_env v :=
  write (implode (lit "lab_to_target_line_bytes")) lab_to_target_line_bytes_v from_labProg_env_105

/- HOL4: lab_to_target_prog_to_bytes_v =
  Recclosure (merge_env from_labProg_env_106 (merge_env from_labProg_env init_env))
    [(«lab_to_target_prog_to_bytes»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
          Mat (Var (Short «v7»))
            [(Pcon (SOME (Short «Section»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v4»))
                [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «lab_to_target_prog_to_bytes»); Var (Short «v6»)]);
                 (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                  App ListAppend
                    [App Opapp [Var (Short «lab_to_target_line_bytes»); Var (Short «v2»)];
                     App Opapp
                       [Var (Short «lab_to_target_prog_to_bytes»);
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Section»)) [Var (Short «v5»); Var (Short «v1»); Var (Short «v3»)];
                           Var (Short «v6»)]]])])])])] «lab_to_target_prog_to_bytes» -/
def lab_to_target_prog_to_bytes_v : v :=
  Recclosure (merge_env from_labProg_env_106 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_prog_to_bytes"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "Section"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_prog_to_bytes"))),
                              Ident («namespace».Short (implode (lit "v6")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App ListAppend
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_line_bytes"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "lab_to_target_prog_to_bytes"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Section"))))
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v1"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v6")))]]])])])])]
    (implode (lit "lab_to_target_prog_to_bytes"))

/- HOL4: from_labProg_env_107 = write «lab_to_target_prog_to_bytes» lab_to_target_prog_to_bytes_v from_labProg_env_106 -/
def from_labProg_env_107 : sem_env v :=
  write (implode (lit "lab_to_target_prog_to_bytes")) lab_to_target_prog_to_bytes_v from_labProg_env_106

/- HOL4: lab_to_target_sec_length_v =
  Recclosure (merge_env from_labProg_env_107 (merge_env from_labProg_env init_env))
    [(«lab_to_target_sec_length»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v13»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v14»));
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Mat (Var (Short «v12»))
               [(Pcon (SOME (Short «Label»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «lab_to_target_sec_length»); Var (Short «v11»)];
                    App (Arith Add IntT) [Var (Short «v14»); Var (Short «v1»)]]);
                (Pcon (SOME (Short «Asm»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                 App Opapp
                   [App Opapp [Var (Short «lab_to_target_sec_length»); Var (Short «v11»)];
                    App (Arith Add IntT) [Var (Short «v14»); Var (Short «v4»)]]);
                (Pcon (SOME (Short «Labasm»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                 App Opapp
                   [App Opapp [Var (Short «lab_to_target_sec_length»); Var (Short «v11»)];
                    App (Arith Add IntT) [Var (Short «v14»); Var (Short «v7»)]])])]))] «lab_to_target_sec_length» -/
def lab_to_target_sec_length_v : v :=
  Recclosure (merge_env from_labProg_env_107 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_sec_length"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v13"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v14")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "Label"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_sec_length"))),
                              Ident («namespace».Short (implode (lit "v11")))],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v1")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Asm"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_sec_length"))),
                              Ident («namespace».Short (implode (lit "v11")))],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v4")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Labasm"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                          Pvar (implode (lit "v7"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "lab_to_target_sec_length"))),
                              Ident («namespace».Short (implode (lit "v11")))],
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v14"))),
                              Ident («namespace».Short (implode (lit "v7")))]])])]))]
    (implode (lit "lab_to_target_sec_length"))

/- HOL4: from_labProg_env_108 = write «lab_to_target_sec_length» lab_to_target_sec_length_v from_labProg_env_107 -/
def from_labProg_env_108 : sem_env v :=
  write (implode (lit "lab_to_target_sec_length")) lab_to_target_sec_length_v from_labProg_env_107

/- HOL4: lab_to_target_get_symbols_v =
  Recclosure (merge_env from_labProg_env_108 (merge_env from_labProg_env init_env))
    [(«lab_to_target_get_symbols»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «Section»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                 Mat (Var (Short «v4»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Metadata»))) [Pvar «v3»; Pvar «v2»],
                     Let (SOME «v1»)
                       (App Opapp [App Opapp [Var (Short «lab_to_target_sec_length»); Var (Short «v5»)]; Lit (IntLit 0)])
                       (Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v3»); Con NONE [Var (Short «v10»); Var (Short «v1»)]];
                           App Opapp
                             [App Opapp
                                [Var (Short «lab_to_target_get_symbols»);
                                 App (Arith Add IntT) [Var (Short «v10»); Var (Short «v1»)]]; Var (Short «v7»)]]))])])]))]
    «lab_to_target_get_symbols» -/
def lab_to_target_get_symbols_v : v :=
  Recclosure (merge_env from_labProg_env_108 (merge_env from_labProg_env init_env))
    [(implode (lit "lab_to_target_get_symbols"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "Section"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Metadata")))))
                              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            Let (some (implode (lit "v1")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_sec_length"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (IntLit (int_of_num 0))])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v10"))),
                                          Ident («namespace».Short (implode (lit "v1")))]],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "lab_to_target_get_symbols"))),
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Ident («namespace».Short (implode (lit "v1")))]],
                                      Ident («namespace».Short (implode (lit "v7")))]]))])])]))]
    (implode (lit "lab_to_target_get_symbols"))

/- HOL4: from_labProg_env_109 = write «lab_to_target_get_symbols» lab_to_target_get_symbols_v from_labProg_env_108 -/
def from_labProg_env_109 : sem_env v :=
  write (implode (lit "lab_to_target_get_symbols")) lab_to_target_get_symbols_v from_labProg_env_108

/- HOL4: lab_to_target_compile_lab_v =
  Closure (merge_env from_labProg_env_109 (merge_env from_labProg_env init_env)) «v13»
    (Fun «v14»
       (Fun «v15»
          (Let (SOME «v12») (App Opapp [Var (Short «lab_to_target_find_ffi_names»); Var (Short «v15»)])
             (Let (SOME «v10»)
                (Mat (App Opapp [Var (Short «lab_to_target_recordtypeconfigseldefffi_names»); Var (Short «v14»)])
                   [(Pcon (SOME (Short «None»)) [],
                     Con NONE [Var (Short «v12»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                     Con NONE
                       [Var (Short «v11»);
                        App Opapp [App Opapp [Var (Short «misc_list_subset»); Var (Short «v12»)]; Var (Short «v11»)]])])
                (Mat (Var (Short «v10»))
                   [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                     If (Var (Short «v8»))
                       (Mat
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «from_labprog_remove_labels_hash»);
                                                App Opapp
                                                  [Var (Short «lab_to_target_recordtypeconfigseldefinit_clock»);
                                                   Var (Short «v14»)]]; Var (Short «v13»)];
                                          App Opapp
                                            [Var (Short «lab_to_target_recordtypeconfigseldefpos»); Var (Short «v14»)]];
                                       App Opapp
                                         [Var (Short «lab_to_target_recordtypeconfigseldeflabels»); Var (Short «v14»)]];
                                    Var (Short «v9»)];
                                 App Opapp
                                   [Var (Short «lab_to_target_recordtypeconfigseldefhash_size»); Var (Short «v14»)]];
                              Var (Short «v15»)])
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                            Mat (Var (Short «v7»))
                              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                Let (SOME «v4»)
                                  (App Opapp [Var (Short «lab_to_target_prog_to_bytes»); Var (Short «v6»)])
                                  (Let (SOME «v3»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «lab_to_target_get_shmem_info»); Var (Short «v6»)];
                                               App Opapp
                                                 [Var (Short «lab_to_target_recordtypeconfigseldefpos»);
                                                  Var (Short «v14»)]]; Con (SOME (Short «[]»)) []];
                                         Con (SOME (Short «[]»)) []])
                                     (Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con (SOME (Short «Some»))
                                            [Con NONE
                                               [Var (Short «v4»);
                                                App Opapp
                                                  [App Opapp
                                                     [Var (Short «lab_to_target_recordtypeconfigseldeflabels_fupd»);
                                                      App Opapp [Var (Short «const»); Var (Short «v5»)]];
                                                   App Opapp
                                                     [App Opapp
                                                        [Var
                                                           (Short «lab_to_target_recordtypeconfigseldefsec_pos_len_fupd»);
                                                         App Opapp
                                                           [Var (Short «const»);
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var (Short «lab_to_target_get_symbols»);
                                                                  App Opapp
                                                                    [Var
                                                                       (Short «lab_to_target_recordtypeconfigseldefpos»);
                                                                     Var (Short «v14»)]]; Var (Short «v6»)]]];
                                                      App Opapp
                                                        [App Opapp
                                                           [Var (Short «lab_to_target_recordtypeconfigseldefpos_fupd»);
                                                            App Opapp
                                                              [Var (Short «const»);
                                                               App (Arith Add IntT)
                                                                 [App Opapp
                                                                    [Var (Long «List» (Short «length»));
                                                                     Var (Short «v4»)];
                                                                  App Opapp
                                                                    [Var
                                                                       (Short «lab_to_target_recordtypeconfigseldefpos»);
                                                                     Var (Short «v14»)]]]];
                                                         App Opapp
                                                           [App Opapp
                                                              [Var
                                                                 (Short
                                                                    «lab_to_target_recordtypeconfigseldefffi_names_fupd»);
                                                               App Opapp
                                                                 [Var (Short «const»);
                                                                  Con (SOME (Short «Some»))
                                                                    [App ListAppend [Var (Short «v9»); Var (Short «v2»)]]]];
                                                            App Opapp
                                                              [App Opapp
                                                                 [Var
                                                                    (Short
                                                                       «lab_to_target_recordtypeconfigseldefshmem_extra_fupd»);
                                                                  App Opapp [Var (Short «const»); Var (Short «v1»)]];
                                                               Var (Short «v14»)]]]]]]])])))])])
                       (Con (SOME (Short «None»)) []))]))))) -/
def lab_to_target_compile_lab_v : v :=
  Closure (merge_env from_labProg_env_109 (merge_env from_labProg_env init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Fun (implode (lit "v15"))
        (Let (some (implode (lit "v12")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "lab_to_target_find_ffi_names"))),
              Ident («namespace».Short (implode (lit "v15")))])
          (Let (some (implode (lit "v10")))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "lab_to_target_recordtypeconfigseldefffi_names"))),
                  Ident («namespace».Short (implode (lit "v14")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v12"))),
                      App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v11"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_list_subset"))),
                              Ident («namespace».Short (implode (lit "v12")))],
                          Ident («namespace».Short (implode (lit "v11")))]])])
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  If (Ident («namespace».Short (implode (lit "v8"))))
                    (Mat
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "from_labprog_remove_labels_hash"))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "lab_to_target_recordtypeconfigseldefinit_clock"))),
                                                      Ident («namespace».Short (implode (lit "v14")))]],
                                              Ident («namespace».Short (implode (lit "v13")))],
                                          App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "lab_to_target_recordtypeconfigseldefpos"))),
                                              Ident («namespace».Short (implode (lit "v14")))]],
                                      App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "lab_to_target_recordtypeconfigseldeflabels"))),
                                          Ident («namespace».Short (implode (lit "v14")))]],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              App Opapp
                                [Ident
                                    («namespace».Short (implode (lit "lab_to_target_recordtypeconfigseldefhash_size"))),
                                  Ident («namespace».Short (implode (lit "v14")))]],
                          Ident («namespace».Short (implode (lit "v15")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Let (some (implode (lit "v4")))
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "lab_to_target_prog_to_bytes"))),
                                      Ident («namespace».Short (implode (lit "v6")))])
                                  (Let (some (implode (lit "v3")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "lab_to_target_get_shmem_info"))),
                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "lab_to_target_recordtypeconfigseldefpos"))),
                                                    Ident («namespace».Short (implode (lit "v14")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "lab_to_target_recordtypeconfigseldeflabels_fupd"))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              Ident («namespace».Short (implode (lit "v5")))]],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "lab_to_target_recordtypeconfigseldefsec_pos_len_fupd"))),
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "const"))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "lab_to_target_get_symbols"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "lab_to_target_recordtypeconfigseldefpos"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14")))]],
                                                                      Ident («namespace».Short (implode (lit "v6")))]]],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "lab_to_target_recordtypeconfigseldefpos_fupd"))),
                                                                  App Opapp
                                                                    [Ident («namespace».Short (implode (lit "const"))),
                                                                      App (Arith ast.Add IntT)
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "length")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4")))],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "lab_to_target_recordtypeconfigseldefpos"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14")))]]]],
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "lab_to_target_recordtypeconfigseldefffi_names_fupd"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "const"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Some"))))
                                                                            [App ListAppend
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v9"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))]]]],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "lab_to_target_recordtypeconfigseldefshmem_extra_fupd"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "const"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))]],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v14")))]]]]]]])])))])])
                    (Con (some («namespace».Short (implode (lit "None")))) []))])))))

/- HOL4: from_labProg_env_110 = write «lab_to_target_compile_lab» lab_to_target_compile_lab_v from_labProg_env_109 -/
def from_labProg_env_110 : sem_env v :=
  write (implode (lit "lab_to_target_compile_lab")) lab_to_target_compile_lab_v from_labProg_env_109

/- HOL4: lab_to_target_compile_v =
  Closure (merge_env from_labProg_env_110 (merge_env from_labProg_env init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [App Opapp [App Opapp [Var (Short «lab_to_target_compile_lab»); Var (Short «v1»)]; Var (Short «v2»)];
              App Opapp [Var (Short «lab_filter_filter_skip»); Var (Short «v3»)]]))) -/
def lab_to_target_compile_v : v :=
  Closure (merge_env from_labProg_env_110 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "lab_to_target_compile_lab"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v2")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "lab_filter_filter_skip"))),
                Ident («namespace».Short (implode (lit "v3")))]])))

/- HOL4: from_labProg_env_111 = write «lab_to_target_compile» lab_to_target_compile_v from_labProg_env_110 -/
def from_labProg_env_111 : sem_env v :=
  write (implode (lit "lab_to_target_compile")) lab_to_target_compile_v from_labProg_env_110

/- HOL4: from_labProg_env_112 =
  write_cons «Recordtypenext_indices» (3,TypeStamp «Recordtypenext_indices» 114 0) from_labProg_env_111 -/
def from_labProg_env_112 : sem_env v :=
  write_cons (implode (lit "Recordtypenext_indices")) (3, TypeStamp (implode (lit "Recordtypenext_indices")) 114 0)
    from_labProg_env_111

/- HOL4: source_to_flat_recordtypenext_indicesseldefvidx_v =
  Closure (merge_env from_labProg_env_112 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def source_to_flat_recordtypenext_indicesseldefvidx_v : v :=
  Closure (merge_env from_labProg_env_112 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_113 =
  write «source_to_flat_recordtypenext_indicesseldefvidx» source_to_flat_recordtypenext_indicesseldefvidx_v
    from_labProg_env_112 -/
def from_labProg_env_113 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx"))
    source_to_flat_recordtypenext_indicesseldefvidx_v from_labProg_env_112

/- HOL4: source_to_flat_recordtypenext_indicesseldeftidx_v =
  Closure (merge_env from_labProg_env_113 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_to_flat_recordtypenext_indicesseldeftidx_v : v :=
  Closure (merge_env from_labProg_env_113 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_114 =
  write «source_to_flat_recordtypenext_indicesseldeftidx» source_to_flat_recordtypenext_indicesseldeftidx_v
    from_labProg_env_113 -/
def from_labProg_env_114 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldeftidx"))
    source_to_flat_recordtypenext_indicesseldeftidx_v from_labProg_env_113

/- HOL4: source_to_flat_recordtypenext_indicesseldefeidx_v =
  Closure (merge_env from_labProg_env_114 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def source_to_flat_recordtypenext_indicesseldefeidx_v : v :=
  Closure (merge_env from_labProg_env_114 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_115 =
  write «source_to_flat_recordtypenext_indicesseldefeidx» source_to_flat_recordtypenext_indicesseldefeidx_v
    from_labProg_env_114 -/
def from_labProg_env_115 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldefeidx"))
    source_to_flat_recordtypenext_indicesseldefeidx_v from_labProg_env_114

/- HOL4: source_to_flat_recordtypenext_indicesseldefvidx_fupd_v =
  Closure (merge_env from_labProg_env_115 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypenext_indices»))
              [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def source_to_flat_recordtypenext_indicesseldefvidx_fupd_v : v :=
  Closure (merge_env from_labProg_env_115 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_116 =
  write «source_to_flat_recordtypenext_indicesseldefvidx_fupd» source_to_flat_recordtypenext_indicesseldefvidx_fupd_v
    from_labProg_env_115 -/
def from_labProg_env_116 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx_fupd"))
    source_to_flat_recordtypenext_indicesseldefvidx_fupd_v from_labProg_env_115

/- HOL4: source_to_flat_recordtypenext_indicesseldeftidx_fupd_v =
  Closure (merge_env from_labProg_env_116 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypenext_indices»))
              [Var (Short «v3»); App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def source_to_flat_recordtypenext_indicesseldeftidx_fupd_v : v :=
  Closure (merge_env from_labProg_env_116 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_117 =
  write «source_to_flat_recordtypenext_indicesseldeftidx_fupd» source_to_flat_recordtypenext_indicesseldeftidx_fupd_v
    from_labProg_env_116 -/
def from_labProg_env_117 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldeftidx_fupd"))
    source_to_flat_recordtypenext_indicesseldeftidx_fupd_v from_labProg_env_116

/- HOL4: source_to_flat_recordtypenext_indicesseldefeidx_fupd_v =
  Closure (merge_env from_labProg_env_117 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypenext_indices»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypenext_indices»))
              [Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v4»); Var (Short «v1»)]])])) -/
def source_to_flat_recordtypenext_indicesseldefeidx_fupd_v : v :=
  Closure (merge_env from_labProg_env_117 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypenext_indices"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_118 =
  write «source_to_flat_recordtypenext_indicesseldefeidx_fupd» source_to_flat_recordtypenext_indicesseldefeidx_fupd_v
    from_labProg_env_117 -/
def from_labProg_env_118 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypenext_indicesseldefeidx_fupd"))
    source_to_flat_recordtypenext_indicesseldefeidx_fupd_v from_labProg_env_117

/- HOL4: from_labProg_env_119 = write_cons «Bind_1» (2,TypeStamp «Bind_1» 115 0) from_labProg_env_118 -/
def from_labProg_env_119 : sem_env v :=
  write_cons (implode (lit "Bind_1")) (2, TypeStamp (implode (lit "Bind_1")) 115 0) from_labProg_env_118

/- HOL4: from_labProg_env_120 =
  write_cons «Infoprim» (2,TypeStamp «Infoprim» 116 2)
    (write_cons «Infolit» (1,TypeStamp «Infolit» 116 1)
       (write_cons «Noinfo» (0,TypeStamp «Noinfo» 116 0) from_labProg_env_119)) -/
def from_labProg_env_120 : sem_env v :=
  write_cons (implode (lit "Infoprim")) (2, TypeStamp (implode (lit "Infoprim")) 116 2)
    (write_cons (implode (lit "Infolit")) (1, TypeStamp (implode (lit "Infolit")) 116 1)
      (write_cons (implode (lit "Noinfo")) (0, TypeStamp (implode (lit "Noinfo")) 116 0) from_labProg_env_119))

/- HOL4: from_labProg_env_121 =
  write_cons «Local» (2,TypeStamp «Local» 117 1) (write_cons «Glob» (3,TypeStamp «Glob» 117 0) from_labProg_env_120) -/
def from_labProg_env_121 : sem_env v :=
  write_cons (implode (lit "Local")) (2, TypeStamp (implode (lit "Local")) 117 1)
    (write_cons (implode (lit "Glob")) (3, TypeStamp (implode (lit "Glob")) 117 0) from_labProg_env_120)

/- HOL4: from_labProg_env_122 =
  write_cons «Recordtypeenvironment» (2,TypeStamp «Recordtypeenvironment» 118 0) from_labProg_env_121 -/
def from_labProg_env_122 : sem_env v :=
  write_cons (implode (lit "Recordtypeenvironment")) (2, TypeStamp (implode (lit "Recordtypeenvironment")) 118 0)
    from_labProg_env_121

/- HOL4: source_to_flat_recordtypeenvironmentseldefc_v =
  Closure (merge_env from_labProg_env_122 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeenvironment»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_to_flat_recordtypeenvironmentseldefc_v : v :=
  Closure (merge_env from_labProg_env_122 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_123 =
  write «source_to_flat_recordtypeenvironmentseldefc» source_to_flat_recordtypeenvironmentseldefc_v
    from_labProg_env_122 -/
def from_labProg_env_123 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironmentseldefc")) source_to_flat_recordtypeenvironmentseldefc_v
    from_labProg_env_122

/- HOL4: source_to_flat_recordtypeenvironmentseldefv_v =
  Closure (merge_env from_labProg_env_123 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeenvironment»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def source_to_flat_recordtypeenvironmentseldefv_v : v :=
  Closure (merge_env from_labProg_env_123 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_124 =
  write «source_to_flat_recordtypeenvironmentseldefv» source_to_flat_recordtypeenvironmentseldefv_v
    from_labProg_env_123 -/
def from_labProg_env_124 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironmentseldefv")) source_to_flat_recordtypeenvironmentseldefv_v
    from_labProg_env_123

/- HOL4: source_to_flat_recordtypeenvironmentseldefc_fupd_v =
  Closure (merge_env from_labProg_env_124 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeenvironment»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment»))
              [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def source_to_flat_recordtypeenvironmentseldefc_fupd_v : v :=
  Closure (merge_env from_labProg_env_124 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_125 =
  write «source_to_flat_recordtypeenvironmentseldefc_fupd» source_to_flat_recordtypeenvironmentseldefc_fupd_v
    from_labProg_env_124 -/
def from_labProg_env_125 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironmentseldefc_fupd"))
    source_to_flat_recordtypeenvironmentseldefc_fupd_v from_labProg_env_124

/- HOL4: source_to_flat_recordtypeenvironmentseldefv_fupd_v =
  Closure (merge_env from_labProg_env_125 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeenvironment»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment»))
              [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def source_to_flat_recordtypeenvironmentseldefv_fupd_v : v :=
  Closure (merge_env from_labProg_env_125 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_126 =
  write «source_to_flat_recordtypeenvironmentseldefv_fupd» source_to_flat_recordtypeenvironmentseldefv_fupd_v
    from_labProg_env_125 -/
def from_labProg_env_126 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd"))
    source_to_flat_recordtypeenvironmentseldefv_fupd_v from_labProg_env_125

/- HOL4: from_labProg_env_127 =
  write_cons «Recordtypeconfig_1» (1,TypeStamp «Recordtypeconfig_1» 119 0) from_labProg_env_126 -/
def from_labProg_env_127 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_1")) (1, TypeStamp (implode (lit "Recordtypeconfig_1")) 119 0)
    from_labProg_env_126

/- HOL4: flat_pattern_recordtypeconfigseldefpat_heuristic_v =
  Closure (merge_env from_labProg_env_127 (merge_env from_labProg_env init_env)) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypeconfig_1»)) [Pvar «v1»],Var (Short «v1»))]) -/
def flat_pattern_recordtypeconfigseldefpat_heuristic_v : v :=
  Closure (merge_env from_labProg_env_127 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_1")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_128 =
  write «flat_pattern_recordtypeconfigseldefpat_heuristic» flat_pattern_recordtypeconfigseldefpat_heuristic_v
    from_labProg_env_127 -/
def from_labProg_env_128 : sem_env v :=
  write (implode (lit "flat_pattern_recordtypeconfigseldefpat_heuristic"))
    flat_pattern_recordtypeconfigseldefpat_heuristic_v from_labProg_env_127

/- HOL4: flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v =
  Closure (merge_env from_labProg_env_128 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypeconfig_1»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_1»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v : v :=
  Closure (merge_env from_labProg_env_128 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_1")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_1"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_129 =
  write «flat_pattern_recordtypeconfigseldefpat_heuristic_fupd» flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v
    from_labProg_env_128 -/
def from_labProg_env_129 : sem_env v :=
  write (implode (lit "flat_pattern_recordtypeconfigseldefpat_heuristic_fupd"))
    flat_pattern_recordtypeconfigseldefpat_heuristic_fupd_v from_labProg_env_128

/- HOL4: from_labProg_env_130 =
  write_cons «Recordtypeenvironment_store» (2,TypeStamp «Recordtypeenvironment_store» 120 0) from_labProg_env_129 -/
def from_labProg_env_130 : sem_env v :=
  write_cons (implode (lit "Recordtypeenvironment_store"))
    (2, TypeStamp (implode (lit "Recordtypeenvironment_store")) 120 0) from_labProg_env_129

/- HOL4: source_to_flat_recordtypeenvironment_storeseldefnext_v =
  Closure (merge_env from_labProg_env_130 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Recordtypeenvironment_store»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_to_flat_recordtypeenvironment_storeseldefnext_v : v :=
  Closure (merge_env from_labProg_env_130 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_131 =
  write «source_to_flat_recordtypeenvironment_storeseldefnext» source_to_flat_recordtypeenvironment_storeseldefnext_v
    from_labProg_env_130 -/
def from_labProg_env_131 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_storeseldefnext"))
    source_to_flat_recordtypeenvironment_storeseldefnext_v from_labProg_env_130

/- HOL4: source_to_flat_recordtypeenvironment_storeseldefenv_gens_v =
  Closure (merge_env from_labProg_env_131 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Recordtypeenvironment_store»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def source_to_flat_recordtypeenvironment_storeseldefenv_gens_v : v :=
  Closure (merge_env from_labProg_env_131 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_132 =
  write «source_to_flat_recordtypeenvironment_storeseldefenv_gens»
    source_to_flat_recordtypeenvironment_storeseldefenv_gens_v from_labProg_env_131 -/
def from_labProg_env_132 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_storeseldefenv_gens"))
    source_to_flat_recordtypeenvironment_storeseldefenv_gens_v from_labProg_env_131

/- HOL4: source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v =
  Closure (merge_env from_labProg_env_132 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeenvironment_store»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment_store»))
              [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v : v :=
  Closure (merge_env from_labProg_env_132 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_133 =
  write «source_to_flat_recordtypeenvironment_storeseldefnext_fupd»
    source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v from_labProg_env_132 -/
def from_labProg_env_133 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_storeseldefnext_fupd"))
    source_to_flat_recordtypeenvironment_storeseldefnext_fupd_v from_labProg_env_132

/- HOL4: source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v =
  Closure (merge_env from_labProg_env_133 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeenvironment_store»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment_store»))
              [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v : v :=
  Closure (merge_env from_labProg_env_133 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment_store"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_134 =
  write «source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd»
    source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v from_labProg_env_133 -/
def from_labProg_env_134 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd"))
    source_to_flat_recordtypeenvironment_storeseldefenv_gens_fupd_v from_labProg_env_133

/- HOL4: from_labProg_env_135 =
  write_cons «Recordtypeconfig_2» (4,TypeStamp «Recordtypeconfig_2» 121 0) from_labProg_env_134 -/
def from_labProg_env_135 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_2")) (4, TypeStamp (implode (lit "Recordtypeconfig_2")) 121 0)
    from_labProg_env_134

/- HOL4: source_to_flat_recordtypeconfigseldefnext_v =
  Closure (merge_env from_labProg_env_135 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def source_to_flat_recordtypeconfigseldefnext_v : v :=
  Closure (merge_env from_labProg_env_135 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_136 =
  write «source_to_flat_recordtypeconfigseldefnext» source_to_flat_recordtypeconfigseldefnext_v from_labProg_env_135 -/
def from_labProg_env_136 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefnext")) source_to_flat_recordtypeconfigseldefnext_v
    from_labProg_env_135

/- HOL4: source_to_flat_recordtypeconfigseldefmod_env_v =
  Closure (merge_env from_labProg_env_136 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def source_to_flat_recordtypeconfigseldefmod_env_v : v :=
  Closure (merge_env from_labProg_env_136 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_137 =
  write «source_to_flat_recordtypeconfigseldefmod_env» source_to_flat_recordtypeconfigseldefmod_env_v
    from_labProg_env_136 -/
def from_labProg_env_137 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefmod_env")) source_to_flat_recordtypeconfigseldefmod_env_v
    from_labProg_env_136

/- HOL4: source_to_flat_recordtypeconfigseldefpattern_cfg_v =
  Closure (merge_env from_labProg_env_137 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_to_flat_recordtypeconfigseldefpattern_cfg_v : v :=
  Closure (merge_env from_labProg_env_137 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_138 =
  write «source_to_flat_recordtypeconfigseldefpattern_cfg» source_to_flat_recordtypeconfigseldefpattern_cfg_v
    from_labProg_env_137 -/
def from_labProg_env_138 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefpattern_cfg"))
    source_to_flat_recordtypeconfigseldefpattern_cfg_v from_labProg_env_137

/- HOL4: source_to_flat_recordtypeconfigseldefenvs_v =
  Closure (merge_env from_labProg_env_138 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def source_to_flat_recordtypeconfigseldefenvs_v : v :=
  Closure (merge_env from_labProg_env_138 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_139 =
  write «source_to_flat_recordtypeconfigseldefenvs» source_to_flat_recordtypeconfigseldefenvs_v from_labProg_env_138 -/
def from_labProg_env_139 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefenvs")) source_to_flat_recordtypeconfigseldefenvs_v
    from_labProg_env_138

/- HOL4: source_to_flat_recordtypeconfigseldefnext_fupd_v =
  Closure (merge_env from_labProg_env_139 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_2»))
              [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def source_to_flat_recordtypeconfigseldefnext_fupd_v : v :=
  Closure (merge_env from_labProg_env_139 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_140 =
  write «source_to_flat_recordtypeconfigseldefnext_fupd» source_to_flat_recordtypeconfigseldefnext_fupd_v
    from_labProg_env_139 -/
def from_labProg_env_140 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefnext_fupd"))
    source_to_flat_recordtypeconfigseldefnext_fupd_v from_labProg_env_139

/- HOL4: source_to_flat_recordtypeconfigseldefmod_env_fupd_v =
  Closure (merge_env from_labProg_env_140 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_2»))
              [Var (Short «v4»); App Opapp [Var (Short «v5»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def source_to_flat_recordtypeconfigseldefmod_env_fupd_v : v :=
  Closure (merge_env from_labProg_env_140 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_141 =
  write «source_to_flat_recordtypeconfigseldefmod_env_fupd» source_to_flat_recordtypeconfigseldefmod_env_fupd_v
    from_labProg_env_140 -/
def from_labProg_env_141 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefmod_env_fupd"))
    source_to_flat_recordtypeconfigseldefmod_env_fupd_v from_labProg_env_140

/- HOL4: source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v =
  Closure (merge_env from_labProg_env_141 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_2»))
              [Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v : v :=
  Closure (merge_env from_labProg_env_141 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_142 =
  write «source_to_flat_recordtypeconfigseldefpattern_cfg_fupd» source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v
    from_labProg_env_141 -/
def from_labProg_env_142 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefpattern_cfg_fupd"))
    source_to_flat_recordtypeconfigseldefpattern_cfg_fupd_v from_labProg_env_141

/- HOL4: source_to_flat_recordtypeconfigseldefenvs_fupd_v =
  Closure (merge_env from_labProg_env_142 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_2»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_2»))
              [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v5»); Var (Short «v1»)]])])) -/
def source_to_flat_recordtypeconfigseldefenvs_fupd_v : v :=
  Closure (merge_env from_labProg_env_142 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_2"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_143 =
  write «source_to_flat_recordtypeconfigseldefenvs_fupd» source_to_flat_recordtypeconfigseldefenvs_fupd_v
    from_labProg_env_142 -/
def from_labProg_env_143 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeconfigseldefenvs_fupd"))
    source_to_flat_recordtypeconfigseldefenvs_fupd_v from_labProg_env_142

/- HOL4: from_labProg_env_144 =
  write_cons «Impossible» (0,TypeStamp «Impossible» 122 5)
    (write_cons «Other» (0,TypeStamp «Other» 122 4)
       (write_cons «Int» (1,TypeStamp «Int» 122 3)
          (write_cons «Tuple» (2,TypeStamp «Tuple» 122 2)
             (write_cons «Clos» (4,TypeStamp «Clos» 122 1)
                (write_cons «Closnoinline» (2,TypeStamp «Closnoinline» 122 0) from_labProg_env_143))))) -/
def from_labProg_env_144 : sem_env v :=
  write_cons (implode (lit "Impossible")) (0, TypeStamp (implode (lit "Impossible")) 122 5)
    (write_cons (implode (lit "Other")) (0, TypeStamp (implode (lit "Other")) 122 4)
      (write_cons (implode (lit "Int")) (1, TypeStamp (implode (lit "Int")) 122 3)
        (write_cons (implode (lit "Tuple")) (2, TypeStamp (implode (lit "Tuple")) 122 2)
          (write_cons (implode (lit "Clos")) (4, TypeStamp (implode (lit "Clos")) 122 1)
            (write_cons (implode (lit "Closnoinline")) (2, TypeStamp (implode (lit "Closnoinline")) 122 0)
              from_labProg_env_143)))))

/- HOL4: from_labProg_env_145 =
  write_cons «Recordtypeconfig_3» (4,TypeStamp «Recordtypeconfig_3» 123 0) from_labProg_env_144 -/
def from_labProg_env_145 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_3")) (4, TypeStamp (implode (lit "Recordtypeconfig_3")) 123 0)
    from_labProg_env_144

/- HOL4: clos_known_recordtypeconfigseldefinline_max_body_size_v =
  Closure (merge_env from_labProg_env_145 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def clos_known_recordtypeconfigseldefinline_max_body_size_v : v :=
  Closure (merge_env from_labProg_env_145 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_146 =
  write «clos_known_recordtypeconfigseldefinline_max_body_size» clos_known_recordtypeconfigseldefinline_max_body_size_v
    from_labProg_env_145 -/
def from_labProg_env_146 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinline_max_body_size"))
    clos_known_recordtypeconfigseldefinline_max_body_size_v from_labProg_env_145

/- HOL4: clos_known_recordtypeconfigseldefinline_factor_v =
  Closure (merge_env from_labProg_env_146 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def clos_known_recordtypeconfigseldefinline_factor_v : v :=
  Closure (merge_env from_labProg_env_146 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_147 =
  write «clos_known_recordtypeconfigseldefinline_factor» clos_known_recordtypeconfigseldefinline_factor_v
    from_labProg_env_146 -/
def from_labProg_env_147 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinline_factor"))
    clos_known_recordtypeconfigseldefinline_factor_v from_labProg_env_146

/- HOL4: clos_known_recordtypeconfigseldefinitial_inline_factor_v =
  Closure (merge_env from_labProg_env_147 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def clos_known_recordtypeconfigseldefinitial_inline_factor_v : v :=
  Closure (merge_env from_labProg_env_147 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_148 =
  write «clos_known_recordtypeconfigseldefinitial_inline_factor»
    clos_known_recordtypeconfigseldefinitial_inline_factor_v from_labProg_env_147 -/
def from_labProg_env_148 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinitial_inline_factor"))
    clos_known_recordtypeconfigseldefinitial_inline_factor_v from_labProg_env_147

/- HOL4: clos_known_recordtypeconfigseldefval_approx_spt_v =
  Closure (merge_env from_labProg_env_148 (merge_env from_labProg_env init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def clos_known_recordtypeconfigseldefval_approx_spt_v : v :=
  Closure (merge_env from_labProg_env_148 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_149 =
  write «clos_known_recordtypeconfigseldefval_approx_spt» clos_known_recordtypeconfigseldefval_approx_spt_v
    from_labProg_env_148 -/
def from_labProg_env_149 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefval_approx_spt"))
    clos_known_recordtypeconfigseldefval_approx_spt_v from_labProg_env_148

/- HOL4: clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v =
  Closure (merge_env from_labProg_env_149 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_3»))
              [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v : v :=
  Closure (merge_env from_labProg_env_149 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_150 =
  write «clos_known_recordtypeconfigseldefinline_max_body_size_fupd»
    clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v from_labProg_env_149 -/
def from_labProg_env_150 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinline_max_body_size_fupd"))
    clos_known_recordtypeconfigseldefinline_max_body_size_fupd_v from_labProg_env_149

/- HOL4: clos_known_recordtypeconfigseldefinline_factor_fupd_v =
  Closure (merge_env from_labProg_env_150 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_3»))
              [Var (Short «v4»); App Opapp [Var (Short «v5»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_known_recordtypeconfigseldefinline_factor_fupd_v : v :=
  Closure (merge_env from_labProg_env_150 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_151 =
  write «clos_known_recordtypeconfigseldefinline_factor_fupd» clos_known_recordtypeconfigseldefinline_factor_fupd_v
    from_labProg_env_150 -/
def from_labProg_env_151 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinline_factor_fupd"))
    clos_known_recordtypeconfigseldefinline_factor_fupd_v from_labProg_env_150

/- HOL4: clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v =
  Closure (merge_env from_labProg_env_151 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_3»))
              [Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v : v :=
  Closure (merge_env from_labProg_env_151 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_152 =
  write «clos_known_recordtypeconfigseldefinitial_inline_factor_fupd»
    clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v from_labProg_env_151 -/
def from_labProg_env_152 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefinitial_inline_factor_fupd"))
    clos_known_recordtypeconfigseldefinitial_inline_factor_fupd_v from_labProg_env_151

/- HOL4: clos_known_recordtypeconfigseldefval_approx_spt_fupd_v =
  Closure (merge_env from_labProg_env_152 (merge_env from_labProg_env init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypeconfig_3»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_3»))
              [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v5»); Var (Short «v1»)]])])) -/
def clos_known_recordtypeconfigseldefval_approx_spt_fupd_v : v :=
  Closure (merge_env from_labProg_env_152 (merge_env from_labProg_env init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_3"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_153 =
  write «clos_known_recordtypeconfigseldefval_approx_spt_fupd» clos_known_recordtypeconfigseldefval_approx_spt_fupd_v
    from_labProg_env_152 -/
def from_labProg_env_153 : sem_env v :=
  write (implode (lit "clos_known_recordtypeconfigseldefval_approx_spt_fupd"))
    clos_known_recordtypeconfigseldefval_approx_spt_fupd_v from_labProg_env_152

/- HOL4: from_labProg_env_154 =
  write_cons «Recordtypeconfig_4» (7,TypeStamp «Recordtypeconfig_4» 124 0) from_labProg_env_153 -/
def from_labProg_env_154 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_4")) (7, TypeStamp (implode (lit "Recordtypeconfig_4")) 124 0)
    from_labProg_env_153

/- HOL4: clos_to_bvl_recordtypeconfigseldefnext_loc_v =
  Closure (merge_env from_labProg_env_154 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def clos_to_bvl_recordtypeconfigseldefnext_loc_v : v :=
  Closure (merge_env from_labProg_env_154 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: from_labProg_env_155 =
  write «clos_to_bvl_recordtypeconfigseldefnext_loc» clos_to_bvl_recordtypeconfigseldefnext_loc_v
    from_labProg_env_154 -/
def from_labProg_env_155 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefnext_loc")) clos_to_bvl_recordtypeconfigseldefnext_loc_v
    from_labProg_env_154

/- HOL4: clos_to_bvl_recordtypeconfigseldefstart_v =
  Closure (merge_env from_labProg_env_155 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def clos_to_bvl_recordtypeconfigseldefstart_v : v :=
  Closure (merge_env from_labProg_env_155 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_156 =
  write «clos_to_bvl_recordtypeconfigseldefstart» clos_to_bvl_recordtypeconfigseldefstart_v from_labProg_env_155 -/
def from_labProg_env_156 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefstart")) clos_to_bvl_recordtypeconfigseldefstart_v
    from_labProg_env_155

/- HOL4: clos_to_bvl_recordtypeconfigseldefdo_mti_v =
  Closure (merge_env from_labProg_env_156 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def clos_to_bvl_recordtypeconfigseldefdo_mti_v : v :=
  Closure (merge_env from_labProg_env_156 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_157 =
  write «clos_to_bvl_recordtypeconfigseldefdo_mti» clos_to_bvl_recordtypeconfigseldefdo_mti_v from_labProg_env_156 -/
def from_labProg_env_157 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_mti")) clos_to_bvl_recordtypeconfigseldefdo_mti_v
    from_labProg_env_156

/- HOL4: clos_to_bvl_recordtypeconfigseldefknown_conf_v =
  Closure (merge_env from_labProg_env_157 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def clos_to_bvl_recordtypeconfigseldefknown_conf_v : v :=
  Closure (merge_env from_labProg_env_157 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_158 =
  write «clos_to_bvl_recordtypeconfigseldefknown_conf» clos_to_bvl_recordtypeconfigseldefknown_conf_v
    from_labProg_env_157 -/
def from_labProg_env_158 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf")) clos_to_bvl_recordtypeconfigseldefknown_conf_v
    from_labProg_env_157

/- HOL4: clos_to_bvl_recordtypeconfigseldefdo_call_v =
  Closure (merge_env from_labProg_env_158 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def clos_to_bvl_recordtypeconfigseldefdo_call_v : v :=
  Closure (merge_env from_labProg_env_158 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_159 =
  write «clos_to_bvl_recordtypeconfigseldefdo_call» clos_to_bvl_recordtypeconfigseldefdo_call_v from_labProg_env_158 -/
def from_labProg_env_159 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_call")) clos_to_bvl_recordtypeconfigseldefdo_call_v
    from_labProg_env_158

/- HOL4: clos_to_bvl_recordtypeconfigseldefcall_state_v =
  Closure (merge_env from_labProg_env_159 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def clos_to_bvl_recordtypeconfigseldefcall_state_v : v :=
  Closure (merge_env from_labProg_env_159 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_160 =
  write «clos_to_bvl_recordtypeconfigseldefcall_state» clos_to_bvl_recordtypeconfigseldefcall_state_v
    from_labProg_env_159 -/
def from_labProg_env_160 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefcall_state")) clos_to_bvl_recordtypeconfigseldefcall_state_v
    from_labProg_env_159

/- HOL4: clos_to_bvl_recordtypeconfigseldefmax_app_v =
  Closure (merge_env from_labProg_env_160 (merge_env from_labProg_env init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Recordtypeconfig_4»))
           [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def clos_to_bvl_recordtypeconfigseldefmax_app_v : v :=
  Closure (merge_env from_labProg_env_160 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_161 =
  write «clos_to_bvl_recordtypeconfigseldefmax_app» clos_to_bvl_recordtypeconfigseldefmax_app_v from_labProg_env_160 -/
def from_labProg_env_161 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app")) clos_to_bvl_recordtypeconfigseldefmax_app_v
    from_labProg_env_160

/- HOL4: clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v =
  Closure (merge_env from_labProg_env_161 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [App Opapp [Var (Short «v8»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v : v :=
  Closure (merge_env from_labProg_env_161 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_162 =
  write «clos_to_bvl_recordtypeconfigseldefnext_loc_fupd» clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v
    from_labProg_env_161 -/
def from_labProg_env_162 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefnext_loc_fupd"))
    clos_to_bvl_recordtypeconfigseldefnext_loc_fupd_v from_labProg_env_161

/- HOL4: clos_to_bvl_recordtypeconfigseldefstart_fupd_v =
  Closure (merge_env from_labProg_env_162 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); App Opapp [Var (Short «v8»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefstart_fupd_v : v :=
  Closure (merge_env from_labProg_env_162 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_163 =
  write «clos_to_bvl_recordtypeconfigseldefstart_fupd» clos_to_bvl_recordtypeconfigseldefstart_fupd_v
    from_labProg_env_162 -/
def from_labProg_env_163 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefstart_fupd")) clos_to_bvl_recordtypeconfigseldefstart_fupd_v
    from_labProg_env_162

/- HOL4: clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v =
  Closure (merge_env from_labProg_env_163 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); Var (Short «v6»); App Opapp [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v : v :=
  Closure (merge_env from_labProg_env_163 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_164 =
  write «clos_to_bvl_recordtypeconfigseldefdo_mti_fupd» clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v
    from_labProg_env_163 -/
def from_labProg_env_164 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_mti_fupd")) clos_to_bvl_recordtypeconfigseldefdo_mti_fupd_v
    from_labProg_env_163

/- HOL4: clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v =
  Closure (merge_env from_labProg_env_164 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v8»); Var (Short «v4»)];
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_164 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_165 =
  write «clos_to_bvl_recordtypeconfigseldefknown_conf_fupd» clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v
    from_labProg_env_164 -/
def from_labProg_env_165 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefknown_conf_fupd"))
    clos_to_bvl_recordtypeconfigseldefknown_conf_fupd_v from_labProg_env_164

/- HOL4: clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v =
  Closure (merge_env from_labProg_env_165 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               App Opapp [Var (Short «v8»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v : v :=
  Closure (merge_env from_labProg_env_165 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_166 =
  write «clos_to_bvl_recordtypeconfigseldefdo_call_fupd» clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v
    from_labProg_env_165 -/
def from_labProg_env_166 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefdo_call_fupd"))
    clos_to_bvl_recordtypeconfigseldefdo_call_fupd_v from_labProg_env_165

/- HOL4: clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v =
  Closure (merge_env from_labProg_env_166 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v8»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v : v :=
  Closure (merge_env from_labProg_env_166 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_167 =
  write «clos_to_bvl_recordtypeconfigseldefcall_state_fupd» clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v
    from_labProg_env_166 -/
def from_labProg_env_167 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefcall_state_fupd"))
    clos_to_bvl_recordtypeconfigseldefcall_state_fupd_v from_labProg_env_166

/- HOL4: clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v =
  Closure (merge_env from_labProg_env_167 (merge_env from_labProg_env init_env)) «v8»
    (Fun «v9»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Recordtypeconfig_4»))
              [Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_4»))
              [Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); App Opapp [Var (Short «v8»); Var (Short «v1»)]])])) -/
def clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v : v :=
  Closure (merge_env from_labProg_env_167 (merge_env from_labProg_env init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v9"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_4"))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_168 =
  write «clos_to_bvl_recordtypeconfigseldefmax_app_fupd» clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v
    from_labProg_env_167 -/
def from_labProg_env_168 : sem_env v :=
  write (implode (lit "clos_to_bvl_recordtypeconfigseldefmax_app_fupd"))
    clos_to_bvl_recordtypeconfigseldefmax_app_fupd_v from_labProg_env_167

/- HOL4: from_labProg_env_169 =
  write_cons «Recordtypeconfig_5» (10,TypeStamp «Recordtypeconfig_5» 125 0) from_labProg_env_168 -/
def from_labProg_env_169 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_5")) (10, TypeStamp (implode (lit "Recordtypeconfig_5")) 125 0)
    from_labProg_env_168

/- HOL4: bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v =
  Closure (merge_env from_labProg_env_169 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v10»))]) -/
def bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v : v :=
  Closure (merge_env from_labProg_env_169 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: from_labProg_env_170 =
  write «bvl_to_bvi_recordtypeconfigseldefinline_size_limit» bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v
    from_labProg_env_169 -/
def from_labProg_env_170 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefinline_size_limit"))
    bvl_to_bvi_recordtypeconfigseldefinline_size_limit_v from_labProg_env_169

/- HOL4: bvl_to_bvi_recordtypeconfigseldefexp_cut_v =
  Closure (merge_env from_labProg_env_170 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v9»))]) -/
def bvl_to_bvi_recordtypeconfigseldefexp_cut_v : v :=
  Closure (merge_env from_labProg_env_170 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: from_labProg_env_171 =
  write «bvl_to_bvi_recordtypeconfigseldefexp_cut» bvl_to_bvi_recordtypeconfigseldefexp_cut_v from_labProg_env_170 -/
def from_labProg_env_171 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefexp_cut")) bvl_to_bvi_recordtypeconfigseldefexp_cut_v
    from_labProg_env_170

/- HOL4: bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v =
  Closure (merge_env from_labProg_env_171 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v8»))]) -/
def bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v : v :=
  Closure (merge_env from_labProg_env_171 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: from_labProg_env_172 =
  write «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq» bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v
    from_labProg_env_171 -/
def from_labProg_env_172 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq"))
    bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_v from_labProg_env_171

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name1_v =
  Closure (merge_env from_labProg_env_172 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v7»))]) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name1_v : v :=
  Closure (merge_env from_labProg_env_172 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: from_labProg_env_173 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name1» bvl_to_bvi_recordtypeconfigseldefnext_name1_v
    from_labProg_env_172 -/
def from_labProg_env_173 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name1")) bvl_to_bvi_recordtypeconfigseldefnext_name1_v
    from_labProg_env_172

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name2_v =
  Closure (merge_env from_labProg_env_173 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v6»))]) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name2_v : v :=
  Closure (merge_env from_labProg_env_173 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_174 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name2» bvl_to_bvi_recordtypeconfigseldefnext_name2_v
    from_labProg_env_173 -/
def from_labProg_env_174 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name2")) bvl_to_bvi_recordtypeconfigseldefnext_name2_v
    from_labProg_env_173

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name3_v =
  Closure (merge_env from_labProg_env_174 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v5»))]) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name3_v : v :=
  Closure (merge_env from_labProg_env_174 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_175 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name3» bvl_to_bvi_recordtypeconfigseldefnext_name3_v
    from_labProg_env_174 -/
def from_labProg_env_175 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name3")) bvl_to_bvi_recordtypeconfigseldefnext_name3_v
    from_labProg_env_174

/- HOL4: bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v =
  Closure (merge_env from_labProg_env_175 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v4»))]) -/
def bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v : v :=
  Closure (merge_env from_labProg_env_175 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_176 =
  write «bvl_to_bvi_recordtypeconfigseldefdo_tailrec» bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v
    from_labProg_env_175 -/
def from_labProg_env_176 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tailrec")) bvl_to_bvi_recordtypeconfigseldefdo_tailrec_v
    from_labProg_env_175

/- HOL4: bvl_to_bvi_recordtypeconfigseldefdo_tmc_v =
  Closure (merge_env from_labProg_env_176 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v3»))]) -/
def bvl_to_bvi_recordtypeconfigseldefdo_tmc_v : v :=
  Closure (merge_env from_labProg_env_176 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_177 =
  write «bvl_to_bvi_recordtypeconfigseldefdo_tmc» bvl_to_bvi_recordtypeconfigseldefdo_tmc_v from_labProg_env_176 -/
def from_labProg_env_177 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tmc")) bvl_to_bvi_recordtypeconfigseldefdo_tmc_v
    from_labProg_env_176

/- HOL4: bvl_to_bvi_recordtypeconfigseldefinlines_v =
  Closure (merge_env from_labProg_env_177 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v2»))]) -/
def bvl_to_bvi_recordtypeconfigseldefinlines_v : v :=
  Closure (merge_env from_labProg_env_177 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_178 =
  write «bvl_to_bvi_recordtypeconfigseldefinlines» bvl_to_bvi_recordtypeconfigseldefinlines_v from_labProg_env_177 -/
def from_labProg_env_178 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefinlines")) bvl_to_bvi_recordtypeconfigseldefinlines_v
    from_labProg_env_177

/- HOL4: bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v =
  Closure (merge_env from_labProg_env_178 (merge_env from_labProg_env init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeconfig_5»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v1»))]) -/
def bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v : v :=
  Closure (merge_env from_labProg_env_178 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_179 =
  write «bvl_to_bvi_recordtypeconfigseldefbvi_inlines» bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v
    from_labProg_env_178 -/
def from_labProg_env_179 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefbvi_inlines")) bvl_to_bvi_recordtypeconfigseldefbvi_inlines_v
    from_labProg_env_178

/- HOL4: bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v =
  Closure (merge_env from_labProg_env_179 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [App Opapp [Var (Short «v11»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v : v :=
  Closure (merge_env from_labProg_env_179 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_180 =
  write «bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd»
    bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v from_labProg_env_179 -/
def from_labProg_env_180 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd"))
    bvl_to_bvi_recordtypeconfigseldefinline_size_limit_fupd_v from_labProg_env_179

/- HOL4: bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v =
  Closure (merge_env from_labProg_env_180 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v : v :=
  Closure (merge_env from_labProg_env_180 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_181 =
  write «bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd» bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v
    from_labProg_env_180 -/
def from_labProg_env_181 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd")) bvl_to_bvi_recordtypeconfigseldefexp_cut_fupd_v
    from_labProg_env_180

/- HOL4: bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v =
  Closure (merge_env from_labProg_env_181 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); App Opapp [Var (Short «v11»); Var (Short «v8»)]; Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v : v :=
  Closure (merge_env from_labProg_env_181 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_182 =
  write «bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd»
    bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v from_labProg_env_181 -/
def from_labProg_env_182 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd"))
    bvl_to_bvi_recordtypeconfigseldefsplit_main_at_seq_fupd_v from_labProg_env_181

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v =
  Closure (merge_env from_labProg_env_182 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); App Opapp [Var (Short «v11»); Var (Short «v7»)];
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v : v :=
  Closure (merge_env from_labProg_env_182 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_183 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd» bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v
    from_labProg_env_182 -/
def from_labProg_env_183 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd"))
    bvl_to_bvi_recordtypeconfigseldefnext_name1_fupd_v from_labProg_env_182

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v =
  Closure (merge_env from_labProg_env_183 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               App Opapp [Var (Short «v11»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v : v :=
  Closure (merge_env from_labProg_env_183 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_184 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd» bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v
    from_labProg_env_183 -/
def from_labProg_env_184 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd"))
    bvl_to_bvi_recordtypeconfigseldefnext_name2_fupd_v from_labProg_env_183

/- HOL4: bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v =
  Closure (merge_env from_labProg_env_184 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               App Opapp [Var (Short «v11»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v : v :=
  Closure (merge_env from_labProg_env_184 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_185 =
  write «bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd» bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v
    from_labProg_env_184 -/
def from_labProg_env_185 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd"))
    bvl_to_bvi_recordtypeconfigseldefnext_name3_fupd_v from_labProg_env_184

/- HOL4: bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v =
  Closure (merge_env from_labProg_env_185 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); App Opapp [Var (Short «v11»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v : v :=
  Closure (merge_env from_labProg_env_185 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_186 =
  write «bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd» bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v
    from_labProg_env_185 -/
def from_labProg_env_186 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd"))
    bvl_to_bvi_recordtypeconfigseldefdo_tailrec_fupd_v from_labProg_env_185

/- HOL4: bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v =
  Closure (merge_env from_labProg_env_186 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v11»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v : v :=
  Closure (merge_env from_labProg_env_186 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_187 =
  write «bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd» bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v
    from_labProg_env_186 -/
def from_labProg_env_187 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd")) bvl_to_bvi_recordtypeconfigseldefdo_tmc_fupd_v
    from_labProg_env_186

/- HOL4: bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v =
  Closure (merge_env from_labProg_env_187 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v11»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v : v :=
  Closure (merge_env from_labProg_env_187 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_188 =
  write «bvl_to_bvi_recordtypeconfigseldefinlines_fupd» bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v
    from_labProg_env_187 -/
def from_labProg_env_188 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefinlines_fupd")) bvl_to_bvi_recordtypeconfigseldefinlines_fupd_v
    from_labProg_env_187

/- HOL4: bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v =
  Closure (merge_env from_labProg_env_188 (merge_env from_labProg_env init_env)) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeconfig_5»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_5»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v11»); Var (Short «v1»)]])])) -/
def bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v : v :=
  Closure (merge_env from_labProg_env_188 (merge_env from_labProg_env init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Mat (Ident («namespace».Short (implode (lit "v12"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_5"))))
              [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_189 =
  write «bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd» bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v
    from_labProg_env_188 -/
def from_labProg_env_189 : sem_env v :=
  write (implode (lit "bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd"))
    bvl_to_bvi_recordtypeconfigseldefbvi_inlines_fupd_v from_labProg_env_188

/- HOL4: from_labProg_env_190 =
  write_cons «Generational» (1,TypeStamp «Generational» 126 2)
    (write_cons «Simple» (0,TypeStamp «Simple» 126 1)
       (write_cons «None_1» (0,TypeStamp «None_1» 126 0) from_labProg_env_189)) -/
def from_labProg_env_190 : sem_env v :=
  write_cons (implode (lit "Generational")) (1, TypeStamp (implode (lit "Generational")) 126 2)
    (write_cons (implode (lit "Simple")) (0, TypeStamp (implode (lit "Simple")) 126 1)
      (write_cons (implode (lit "None_1")) (0, TypeStamp (implode (lit "None_1")) 126 0) from_labProg_env_189))

/- HOL4: from_labProg_env_191 =
  write_cons «Recordtypeconfig_6» (14,TypeStamp «Recordtypeconfig_6» 127 0) from_labProg_env_190 -/
def from_labProg_env_191 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_6")) (14, TypeStamp (implode (lit "Recordtypeconfig_6")) 127 0)
    from_labProg_env_190

/- HOL4: data_to_word_recordtypeconfigseldeftag_bits_v =
  Closure (merge_env from_labProg_env_191 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v14»))]) -/
def data_to_word_recordtypeconfigseldeftag_bits_v : v :=
  Closure (merge_env from_labProg_env_191 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v14"))))])

/- HOL4: from_labProg_env_192 =
  write «data_to_word_recordtypeconfigseldeftag_bits» data_to_word_recordtypeconfigseldeftag_bits_v
    from_labProg_env_191 -/
def from_labProg_env_192 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")) data_to_word_recordtypeconfigseldeftag_bits_v
    from_labProg_env_191

/- HOL4: data_to_word_recordtypeconfigseldeflen_bits_v =
  Closure (merge_env from_labProg_env_192 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v13»))]) -/
def data_to_word_recordtypeconfigseldeflen_bits_v : v :=
  Closure (merge_env from_labProg_env_192 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v13"))))])

/- HOL4: from_labProg_env_193 =
  write «data_to_word_recordtypeconfigseldeflen_bits» data_to_word_recordtypeconfigseldeflen_bits_v
    from_labProg_env_192 -/
def from_labProg_env_193 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")) data_to_word_recordtypeconfigseldeflen_bits_v
    from_labProg_env_192

/- HOL4: data_to_word_recordtypeconfigseldefpad_bits_v =
  Closure (merge_env from_labProg_env_193 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v12»))]) -/
def data_to_word_recordtypeconfigseldefpad_bits_v : v :=
  Closure (merge_env from_labProg_env_193 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v12"))))])

/- HOL4: from_labProg_env_194 =
  write «data_to_word_recordtypeconfigseldefpad_bits» data_to_word_recordtypeconfigseldefpad_bits_v
    from_labProg_env_193 -/
def from_labProg_env_194 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefpad_bits")) data_to_word_recordtypeconfigseldefpad_bits_v
    from_labProg_env_193

/- HOL4: data_to_word_recordtypeconfigseldeflen_size_v =
  Closure (merge_env from_labProg_env_194 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v11»))]) -/
def data_to_word_recordtypeconfigseldeflen_size_v : v :=
  Closure (merge_env from_labProg_env_194 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v11"))))])

/- HOL4: from_labProg_env_195 =
  write «data_to_word_recordtypeconfigseldeflen_size» data_to_word_recordtypeconfigseldeflen_size_v
    from_labProg_env_194 -/
def from_labProg_env_195 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeflen_size")) data_to_word_recordtypeconfigseldeflen_size_v
    from_labProg_env_194

/- HOL4: data_to_word_recordtypeconfigseldefarch_width_v =
  Closure (merge_env from_labProg_env_195 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v10»))]) -/
def data_to_word_recordtypeconfigseldefarch_width_v : v :=
  Closure (merge_env from_labProg_env_195 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: from_labProg_env_196 =
  write «data_to_word_recordtypeconfigseldefarch_width» data_to_word_recordtypeconfigseldefarch_width_v
    from_labProg_env_195 -/
def from_labProg_env_196 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefarch_width")) data_to_word_recordtypeconfigseldefarch_width_v
    from_labProg_env_195

/- HOL4: data_to_word_recordtypeconfigseldefhas_div_v =
  Closure (merge_env from_labProg_env_196 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v9»))]) -/
def data_to_word_recordtypeconfigseldefhas_div_v : v :=
  Closure (merge_env from_labProg_env_196 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: from_labProg_env_197 =
  write «data_to_word_recordtypeconfigseldefhas_div» data_to_word_recordtypeconfigseldefhas_div_v
    from_labProg_env_196 -/
def from_labProg_env_197 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_div")) data_to_word_recordtypeconfigseldefhas_div_v
    from_labProg_env_196

/- HOL4: data_to_word_recordtypeconfigseldefhas_longdiv_v =
  Closure (merge_env from_labProg_env_197 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v8»))]) -/
def data_to_word_recordtypeconfigseldefhas_longdiv_v : v :=
  Closure (merge_env from_labProg_env_197 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: from_labProg_env_198 =
  write «data_to_word_recordtypeconfigseldefhas_longdiv» data_to_word_recordtypeconfigseldefhas_longdiv_v
    from_labProg_env_197 -/
def from_labProg_env_198 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_longdiv"))
    data_to_word_recordtypeconfigseldefhas_longdiv_v from_labProg_env_197

/- HOL4: data_to_word_recordtypeconfigseldefhas_imul_v =
  Closure (merge_env from_labProg_env_198 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def data_to_word_recordtypeconfigseldefhas_imul_v : v :=
  Closure (merge_env from_labProg_env_198 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: from_labProg_env_199 =
  write «data_to_word_recordtypeconfigseldefhas_imul» data_to_word_recordtypeconfigseldefhas_imul_v
    from_labProg_env_198 -/
def from_labProg_env_199 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_imul")) data_to_word_recordtypeconfigseldefhas_imul_v
    from_labProg_env_198

/- HOL4: data_to_word_recordtypeconfigseldefhas_idiv_v =
  Closure (merge_env from_labProg_env_199 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def data_to_word_recordtypeconfigseldefhas_idiv_v : v :=
  Closure (merge_env from_labProg_env_199 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_200 =
  write «data_to_word_recordtypeconfigseldefhas_idiv» data_to_word_recordtypeconfigseldefhas_idiv_v
    from_labProg_env_199 -/
def from_labProg_env_200 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_idiv")) data_to_word_recordtypeconfigseldefhas_idiv_v
    from_labProg_env_199

/- HOL4: data_to_word_recordtypeconfigseldefhas_fp_ops_v =
  Closure (merge_env from_labProg_env_200 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def data_to_word_recordtypeconfigseldefhas_fp_ops_v : v :=
  Closure (merge_env from_labProg_env_200 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_201 =
  write «data_to_word_recordtypeconfigseldefhas_fp_ops» data_to_word_recordtypeconfigseldefhas_fp_ops_v
    from_labProg_env_200 -/
def from_labProg_env_201 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_ops")) data_to_word_recordtypeconfigseldefhas_fp_ops_v
    from_labProg_env_200

/- HOL4: data_to_word_recordtypeconfigseldefhas_fp_tern_v =
  Closure (merge_env from_labProg_env_201 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def data_to_word_recordtypeconfigseldefhas_fp_tern_v : v :=
  Closure (merge_env from_labProg_env_201 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_202 =
  write «data_to_word_recordtypeconfigseldefhas_fp_tern» data_to_word_recordtypeconfigseldefhas_fp_tern_v
    from_labProg_env_201 -/
def from_labProg_env_202 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_tern"))
    data_to_word_recordtypeconfigseldefhas_fp_tern_v from_labProg_env_201

/- HOL4: data_to_word_recordtypeconfigseldefbe_v =
  Closure (merge_env from_labProg_env_202 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def data_to_word_recordtypeconfigseldefbe_v : v :=
  Closure (merge_env from_labProg_env_202 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_203 =
  write «data_to_word_recordtypeconfigseldefbe» data_to_word_recordtypeconfigseldefbe_v from_labProg_env_202 -/
def from_labProg_env_203 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefbe")) data_to_word_recordtypeconfigseldefbe_v
    from_labProg_env_202

/- HOL4: data_to_word_recordtypeconfigseldefcall_empty_ffi_v =
  Closure (merge_env from_labProg_env_203 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def data_to_word_recordtypeconfigseldefcall_empty_ffi_v : v :=
  Closure (merge_env from_labProg_env_203 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_204 =
  write «data_to_word_recordtypeconfigseldefcall_empty_ffi» data_to_word_recordtypeconfigseldefcall_empty_ffi_v
    from_labProg_env_203 -/
def from_labProg_env_204 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefcall_empty_ffi"))
    data_to_word_recordtypeconfigseldefcall_empty_ffi_v from_labProg_env_203

/- HOL4: data_to_word_recordtypeconfigseldefgc_kind_v =
  Closure (merge_env from_labProg_env_204 (merge_env from_labProg_env init_env)) «v15»
    (Mat (Var (Short «v15»))
       [(Pcon (SOME (Short «Recordtypeconfig_6»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
            Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def data_to_word_recordtypeconfigseldefgc_kind_v : v :=
  Closure (merge_env from_labProg_env_204 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Mat (Ident («namespace».Short (implode (lit "v15"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_205 =
  write «data_to_word_recordtypeconfigseldefgc_kind» data_to_word_recordtypeconfigseldefgc_kind_v
    from_labProg_env_204 -/
def from_labProg_env_205 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefgc_kind")) data_to_word_recordtypeconfigseldefgc_kind_v
    from_labProg_env_204

/- HOL4: data_to_word_recordtypeconfigseldeftag_bits_fupd_v =
  Closure (merge_env from_labProg_env_205 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [App Opapp [Var (Short «v15»); Var (Short «v14»)]; Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldeftag_bits_fupd_v : v :=
  Closure (merge_env from_labProg_env_205 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))],
                Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_206 =
  write «data_to_word_recordtypeconfigseldeftag_bits_fupd» data_to_word_recordtypeconfigseldeftag_bits_fupd_v
    from_labProg_env_205 -/
def from_labProg_env_206 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeftag_bits_fupd"))
    data_to_word_recordtypeconfigseldeftag_bits_fupd_v from_labProg_env_205

/- HOL4: data_to_word_recordtypeconfigseldeflen_bits_fupd_v =
  Closure (merge_env from_labProg_env_206 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); App Opapp [Var (Short «v15»); Var (Short «v13»)]; Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldeflen_bits_fupd_v : v :=
  Closure (merge_env from_labProg_env_206 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v13")))],
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_207 =
  write «data_to_word_recordtypeconfigseldeflen_bits_fupd» data_to_word_recordtypeconfigseldeflen_bits_fupd_v
    from_labProg_env_206 -/
def from_labProg_env_207 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeflen_bits_fupd"))
    data_to_word_recordtypeconfigseldeflen_bits_fupd_v from_labProg_env_206

/- HOL4: data_to_word_recordtypeconfigseldefpad_bits_fupd_v =
  Closure (merge_env from_labProg_env_207 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); App Opapp [Var (Short «v15»); Var (Short «v12»)];
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefpad_bits_fupd_v : v :=
  Closure (merge_env from_labProg_env_207 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_208 =
  write «data_to_word_recordtypeconfigseldefpad_bits_fupd» data_to_word_recordtypeconfigseldefpad_bits_fupd_v
    from_labProg_env_207 -/
def from_labProg_env_208 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefpad_bits_fupd"))
    data_to_word_recordtypeconfigseldefpad_bits_fupd_v from_labProg_env_207

/- HOL4: data_to_word_recordtypeconfigseldeflen_size_fupd_v =
  Closure (merge_env from_labProg_env_208 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               App Opapp [Var (Short «v15»); Var (Short «v11»)]; Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldeflen_size_fupd_v : v :=
  Closure (merge_env from_labProg_env_208 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_209 =
  write «data_to_word_recordtypeconfigseldeflen_size_fupd» data_to_word_recordtypeconfigseldeflen_size_fupd_v
    from_labProg_env_208 -/
def from_labProg_env_209 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldeflen_size_fupd"))
    data_to_word_recordtypeconfigseldeflen_size_fupd_v from_labProg_env_208

/- HOL4: data_to_word_recordtypeconfigseldefarch_width_fupd_v =
  Closure (merge_env from_labProg_env_209 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»);
               App Opapp [Var (Short «v15»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefarch_width_fupd_v : v :=
  Closure (merge_env from_labProg_env_209 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_210 =
  write «data_to_word_recordtypeconfigseldefarch_width_fupd» data_to_word_recordtypeconfigseldefarch_width_fupd_v
    from_labProg_env_209 -/
def from_labProg_env_210 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefarch_width_fupd"))
    data_to_word_recordtypeconfigseldefarch_width_fupd_v from_labProg_env_209

/- HOL4: data_to_word_recordtypeconfigseldefhas_div_fupd_v =
  Closure (merge_env from_labProg_env_210 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               App Opapp [Var (Short «v15»); Var (Short «v9»)]; Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_div_fupd_v : v :=
  Closure (merge_env from_labProg_env_210 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_211 =
  write «data_to_word_recordtypeconfigseldefhas_div_fupd» data_to_word_recordtypeconfigseldefhas_div_fupd_v
    from_labProg_env_210 -/
def from_labProg_env_211 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_div_fupd"))
    data_to_word_recordtypeconfigseldefhas_div_fupd_v from_labProg_env_210

/- HOL4: data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v =
  Closure (merge_env from_labProg_env_211 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); App Opapp [Var (Short «v15»); Var (Short «v8»)]; Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v : v :=
  Closure (merge_env from_labProg_env_211 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_212 =
  write «data_to_word_recordtypeconfigseldefhas_longdiv_fupd» data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v
    from_labProg_env_211 -/
def from_labProg_env_212 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_longdiv_fupd"))
    data_to_word_recordtypeconfigseldefhas_longdiv_fupd_v from_labProg_env_211

/- HOL4: data_to_word_recordtypeconfigseldefhas_imul_fupd_v =
  Closure (merge_env from_labProg_env_212 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); App Opapp [Var (Short «v15»); Var (Short «v7»)]; Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_imul_fupd_v : v :=
  Closure (merge_env from_labProg_env_212 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_213 =
  write «data_to_word_recordtypeconfigseldefhas_imul_fupd» data_to_word_recordtypeconfigseldefhas_imul_fupd_v
    from_labProg_env_212 -/
def from_labProg_env_213 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_imul_fupd"))
    data_to_word_recordtypeconfigseldefhas_imul_fupd_v from_labProg_env_212

/- HOL4: data_to_word_recordtypeconfigseldefhas_idiv_fupd_v =
  Closure (merge_env from_labProg_env_213 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); App Opapp [Var (Short «v15»); Var (Short «v6»)];
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_idiv_fupd_v : v :=
  Closure (merge_env from_labProg_env_213 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_214 =
  write «data_to_word_recordtypeconfigseldefhas_idiv_fupd» data_to_word_recordtypeconfigseldefhas_idiv_fupd_v
    from_labProg_env_213 -/
def from_labProg_env_214 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_idiv_fupd"))
    data_to_word_recordtypeconfigseldefhas_idiv_fupd_v from_labProg_env_213

/- HOL4: data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v =
  Closure (merge_env from_labProg_env_214 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               App Opapp [Var (Short «v15»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v : v :=
  Closure (merge_env from_labProg_env_214 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_215 =
  write «data_to_word_recordtypeconfigseldefhas_fp_ops_fupd» data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v
    from_labProg_env_214 -/
def from_labProg_env_215 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_ops_fupd"))
    data_to_word_recordtypeconfigseldefhas_fp_ops_fupd_v from_labProg_env_214

/- HOL4: data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v =
  Closure (merge_env from_labProg_env_215 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               App Opapp [Var (Short «v15»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v : v :=
  Closure (merge_env from_labProg_env_215 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_216 =
  write «data_to_word_recordtypeconfigseldefhas_fp_tern_fupd» data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v
    from_labProg_env_215 -/
def from_labProg_env_216 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefhas_fp_tern_fupd"))
    data_to_word_recordtypeconfigseldefhas_fp_tern_fupd_v from_labProg_env_215

/- HOL4: data_to_word_recordtypeconfigseldefbe_fupd_v =
  Closure (merge_env from_labProg_env_216 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               Var (Short «v4»); App Opapp [Var (Short «v15»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefbe_fupd_v : v :=
  Closure (merge_env from_labProg_env_216 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_217 =
  write «data_to_word_recordtypeconfigseldefbe_fupd» data_to_word_recordtypeconfigseldefbe_fupd_v
    from_labProg_env_216 -/
def from_labProg_env_217 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefbe_fupd")) data_to_word_recordtypeconfigseldefbe_fupd_v
    from_labProg_env_216

/- HOL4: data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v =
  Closure (merge_env from_labProg_env_217 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v15»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v : v :=
  Closure (merge_env from_labProg_env_217 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_218 =
  write «data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd»
    data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v from_labProg_env_217 -/
def from_labProg_env_218 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd"))
    data_to_word_recordtypeconfigseldefcall_empty_ffi_fupd_v from_labProg_env_217

/- HOL4: data_to_word_recordtypeconfigseldefgc_kind_fupd_v =
  Closure (merge_env from_labProg_env_218 (merge_env from_labProg_env init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon (SOME (Short «Recordtypeconfig_6»))
              [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»;
               Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_6»))
              [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»);
               Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v15»); Var (Short «v1»)]])])) -/
def data_to_word_recordtypeconfigseldefgc_kind_fupd_v : v :=
  Closure (merge_env from_labProg_env_218 (merge_env from_labProg_env init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_6"))))
              [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_219 =
  write «data_to_word_recordtypeconfigseldefgc_kind_fupd» data_to_word_recordtypeconfigseldefgc_kind_fupd_v
    from_labProg_env_218 -/
def from_labProg_env_219 : sem_env v :=
  write (implode (lit "data_to_word_recordtypeconfigseldefgc_kind_fupd"))
    data_to_word_recordtypeconfigseldefgc_kind_fupd_v from_labProg_env_218

/- HOL4: from_labProg_env_220 =
  write_cons «Recordtypeconfig_7» (2,TypeStamp «Recordtypeconfig_7» 128 0) from_labProg_env_219 -/
def from_labProg_env_220 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_7")) (2, TypeStamp (implode (lit "Recordtypeconfig_7")) 128 0)
    from_labProg_env_219

/- HOL4: word_to_word_recordtypeconfigseldefreg_alg_v =
  Closure (merge_env from_labProg_env_220 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeconfig_7»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def word_to_word_recordtypeconfigseldefreg_alg_v : v :=
  Closure (merge_env from_labProg_env_220 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_221 =
  write «word_to_word_recordtypeconfigseldefreg_alg» word_to_word_recordtypeconfigseldefreg_alg_v
    from_labProg_env_220 -/
def from_labProg_env_221 : sem_env v :=
  write (implode (lit "word_to_word_recordtypeconfigseldefreg_alg")) word_to_word_recordtypeconfigseldefreg_alg_v
    from_labProg_env_220

/- HOL4: word_to_word_recordtypeconfigseldefcol_oracle_v =
  Closure (merge_env from_labProg_env_221 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeconfig_7»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def word_to_word_recordtypeconfigseldefcol_oracle_v : v :=
  Closure (merge_env from_labProg_env_221 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_222 =
  write «word_to_word_recordtypeconfigseldefcol_oracle» word_to_word_recordtypeconfigseldefcol_oracle_v
    from_labProg_env_221 -/
def from_labProg_env_222 : sem_env v :=
  write (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle")) word_to_word_recordtypeconfigseldefcol_oracle_v
    from_labProg_env_221

/- HOL4: word_to_word_recordtypeconfigseldefreg_alg_fupd_v =
  Closure (merge_env from_labProg_env_222 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeconfig_7»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_7»)) [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def word_to_word_recordtypeconfigseldefreg_alg_fupd_v : v :=
  Closure (merge_env from_labProg_env_222 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_223 =
  write «word_to_word_recordtypeconfigseldefreg_alg_fupd» word_to_word_recordtypeconfigseldefreg_alg_fupd_v
    from_labProg_env_222 -/
def from_labProg_env_223 : sem_env v :=
  write (implode (lit "word_to_word_recordtypeconfigseldefreg_alg_fupd"))
    word_to_word_recordtypeconfigseldefreg_alg_fupd_v from_labProg_env_222

/- HOL4: word_to_word_recordtypeconfigseldefcol_oracle_fupd_v =
  Closure (merge_env from_labProg_env_223 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeconfig_7»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_7»)) [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def word_to_word_recordtypeconfigseldefcol_oracle_fupd_v : v :=
  Closure (merge_env from_labProg_env_223 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_7"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_224 =
  write «word_to_word_recordtypeconfigseldefcol_oracle_fupd» word_to_word_recordtypeconfigseldefcol_oracle_fupd_v
    from_labProg_env_223 -/
def from_labProg_env_224 : sem_env v :=
  write (implode (lit "word_to_word_recordtypeconfigseldefcol_oracle_fupd"))
    word_to_word_recordtypeconfigseldefcol_oracle_fupd_v from_labProg_env_223

/- HOL4: from_labProg_env_225 =
  write_cons «Recordtypeconfig_8» (2,TypeStamp «Recordtypeconfig_8» 129 0) from_labProg_env_224 -/
def from_labProg_env_225 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_8")) (2, TypeStamp (implode (lit "Recordtypeconfig_8")) 129 0)
    from_labProg_env_224

/- HOL4: word_to_stack_recordtypeconfigseldefbitmaps_length_v =
  Closure (merge_env from_labProg_env_225 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeconfig_8»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def word_to_stack_recordtypeconfigseldefbitmaps_length_v : v :=
  Closure (merge_env from_labProg_env_225 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_226 =
  write «word_to_stack_recordtypeconfigseldefbitmaps_length» word_to_stack_recordtypeconfigseldefbitmaps_length_v
    from_labProg_env_225 -/
def from_labProg_env_226 : sem_env v :=
  write (implode (lit "word_to_stack_recordtypeconfigseldefbitmaps_length"))
    word_to_stack_recordtypeconfigseldefbitmaps_length_v from_labProg_env_225

/- HOL4: word_to_stack_recordtypeconfigseldefstack_frame_size_v =
  Closure (merge_env from_labProg_env_226 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeconfig_8»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def word_to_stack_recordtypeconfigseldefstack_frame_size_v : v :=
  Closure (merge_env from_labProg_env_226 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_227 =
  write «word_to_stack_recordtypeconfigseldefstack_frame_size» word_to_stack_recordtypeconfigseldefstack_frame_size_v
    from_labProg_env_226 -/
def from_labProg_env_227 : sem_env v :=
  write (implode (lit "word_to_stack_recordtypeconfigseldefstack_frame_size"))
    word_to_stack_recordtypeconfigseldefstack_frame_size_v from_labProg_env_226

/- HOL4: word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v =
  Closure (merge_env from_labProg_env_227 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeconfig_8»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_8»)) [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v : v :=
  Closure (merge_env from_labProg_env_227 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_228 =
  write «word_to_stack_recordtypeconfigseldefbitmaps_length_fupd»
    word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v from_labProg_env_227 -/
def from_labProg_env_228 : sem_env v :=
  write (implode (lit "word_to_stack_recordtypeconfigseldefbitmaps_length_fupd"))
    word_to_stack_recordtypeconfigseldefbitmaps_length_fupd_v from_labProg_env_227

/- HOL4: word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v =
  Closure (merge_env from_labProg_env_228 (merge_env from_labProg_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeconfig_8»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_8»)) [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v : v :=
  Closure (merge_env from_labProg_env_228 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_8"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_229 =
  write «word_to_stack_recordtypeconfigseldefstack_frame_size_fupd»
    word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v from_labProg_env_228 -/
def from_labProg_env_229 : sem_env v :=
  write (implode (lit "word_to_stack_recordtypeconfigseldefstack_frame_size_fupd"))
    word_to_stack_recordtypeconfigseldefstack_frame_size_fupd_v from_labProg_env_228

/- HOL4: from_labProg_env_230 =
  write_cons «Recordtypeconfig_9» (3,TypeStamp «Recordtypeconfig_9» 130 0) from_labProg_env_229 -/
def from_labProg_env_230 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_9")) (3, TypeStamp (implode (lit "Recordtypeconfig_9")) 130 0)
    from_labProg_env_229

/- HOL4: stack_to_lab_recordtypeconfigseldefreg_names_v =
  Closure (merge_env from_labProg_env_230 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def stack_to_lab_recordtypeconfigseldefreg_names_v : v :=
  Closure (merge_env from_labProg_env_230 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_231 =
  write «stack_to_lab_recordtypeconfigseldefreg_names» stack_to_lab_recordtypeconfigseldefreg_names_v
    from_labProg_env_230 -/
def from_labProg_env_231 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefreg_names")) stack_to_lab_recordtypeconfigseldefreg_names_v
    from_labProg_env_230

/- HOL4: stack_to_lab_recordtypeconfigseldefjump_v =
  Closure (merge_env from_labProg_env_231 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def stack_to_lab_recordtypeconfigseldefjump_v : v :=
  Closure (merge_env from_labProg_env_231 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_232 =
  write «stack_to_lab_recordtypeconfigseldefjump» stack_to_lab_recordtypeconfigseldefjump_v from_labProg_env_231 -/
def from_labProg_env_232 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefjump")) stack_to_lab_recordtypeconfigseldefjump_v
    from_labProg_env_231

/- HOL4: stack_to_lab_recordtypeconfigseldefperf_calls_v =
  Closure (merge_env from_labProg_env_232 (merge_env from_labProg_env init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def stack_to_lab_recordtypeconfigseldefperf_calls_v : v :=
  Closure (merge_env from_labProg_env_232 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_233 =
  write «stack_to_lab_recordtypeconfigseldefperf_calls» stack_to_lab_recordtypeconfigseldefperf_calls_v
    from_labProg_env_232 -/
def from_labProg_env_233 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls")) stack_to_lab_recordtypeconfigseldefperf_calls_v
    from_labProg_env_232

/- HOL4: stack_to_lab_recordtypeconfigseldefreg_names_fupd_v =
  Closure (merge_env from_labProg_env_233 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_9»))
              [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def stack_to_lab_recordtypeconfigseldefreg_names_fupd_v : v :=
  Closure (merge_env from_labProg_env_233 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_234 =
  write «stack_to_lab_recordtypeconfigseldefreg_names_fupd» stack_to_lab_recordtypeconfigseldefreg_names_fupd_v
    from_labProg_env_233 -/
def from_labProg_env_234 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefreg_names_fupd"))
    stack_to_lab_recordtypeconfigseldefreg_names_fupd_v from_labProg_env_233

/- HOL4: stack_to_lab_recordtypeconfigseldefjump_fupd_v =
  Closure (merge_env from_labProg_env_234 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_9»))
              [Var (Short «v3»); App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def stack_to_lab_recordtypeconfigseldefjump_fupd_v : v :=
  Closure (merge_env from_labProg_env_234 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_235 =
  write «stack_to_lab_recordtypeconfigseldefjump_fupd» stack_to_lab_recordtypeconfigseldefjump_fupd_v
    from_labProg_env_234 -/
def from_labProg_env_235 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefjump_fupd")) stack_to_lab_recordtypeconfigseldefjump_fupd_v
    from_labProg_env_234

/- HOL4: stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v =
  Closure (merge_env from_labProg_env_235 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeconfig_9»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_9»))
              [Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v4»); Var (Short «v1»)]])])) -/
def stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v : v :=
  Closure (merge_env from_labProg_env_235 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_9"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_236 =
  write «stack_to_lab_recordtypeconfigseldefperf_calls_fupd» stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v
    from_labProg_env_235 -/
def from_labProg_env_236 : sem_env v :=
  write (implode (lit "stack_to_lab_recordtypeconfigseldefperf_calls_fupd"))
    stack_to_lab_recordtypeconfigseldefperf_calls_fupd_v from_labProg_env_235

/- HOL4: from_labProg_env_237 =
  write_cons «Recordtypetap_config» (1,TypeStamp «Recordtypetap_config» 131 0) from_labProg_env_236 -/
def from_labProg_env_237 : sem_env v :=
  write_cons (implode (lit "Recordtypetap_config")) (1, TypeStamp (implode (lit "Recordtypetap_config")) 131 0)
    from_labProg_env_236

/- HOL4: preslang_recordtypetap_configseldefexplore_flag_v =
  Closure (merge_env from_labProg_env_237 (merge_env from_labProg_env init_env)) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypetap_config»)) [Pvar «v1»],Var (Short «v1»))]) -/
def preslang_recordtypetap_configseldefexplore_flag_v : v :=
  Closure (merge_env from_labProg_env_237 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypetap_config")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_238 =
  write «preslang_recordtypetap_configseldefexplore_flag» preslang_recordtypetap_configseldefexplore_flag_v
    from_labProg_env_237 -/
def from_labProg_env_238 : sem_env v :=
  write (implode (lit "preslang_recordtypetap_configseldefexplore_flag"))
    preslang_recordtypetap_configseldefexplore_flag_v from_labProg_env_237

/- HOL4: preslang_recordtypetap_configseldefexplore_flag_fupd_v =
  Closure (merge_env from_labProg_env_238 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypetap_config»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypetap_config»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def preslang_recordtypetap_configseldefexplore_flag_fupd_v : v :=
  Closure (merge_env from_labProg_env_238 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypetap_config")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypetap_config"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_239 =
  write «preslang_recordtypetap_configseldefexplore_flag_fupd» preslang_recordtypetap_configseldefexplore_flag_fupd_v
    from_labProg_env_238 -/
def from_labProg_env_239 : sem_env v :=
  write (implode (lit "preslang_recordtypetap_configseldefexplore_flag_fupd"))
    preslang_recordtypetap_configseldefexplore_flag_fupd_v from_labProg_env_238

/- HOL4: from_labProg_env_240 =
  write_cons «Recordtypeconfig_10» (11,TypeStamp «Recordtypeconfig_10» 132 0) from_labProg_env_239 -/
def from_labProg_env_240 : sem_env v :=
  write_cons (implode (lit "Recordtypeconfig_10")) (11, TypeStamp (implode (lit "Recordtypeconfig_10")) 132 0)
    from_labProg_env_239

/- HOL4: backend_recordtypeconfigseldefsource_conf_v =
  Closure (merge_env from_labProg_env_240 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v11»))]) -/
def backend_recordtypeconfigseldefsource_conf_v : v :=
  Closure (merge_env from_labProg_env_240 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v11"))))])

/- HOL4: from_labProg_env_241 =
  write «backend_recordtypeconfigseldefsource_conf» backend_recordtypeconfigseldefsource_conf_v from_labProg_env_240 -/
def from_labProg_env_241 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefsource_conf")) backend_recordtypeconfigseldefsource_conf_v
    from_labProg_env_240

/- HOL4: backend_recordtypeconfigseldefclos_conf_v =
  Closure (merge_env from_labProg_env_241 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v10»))]) -/
def backend_recordtypeconfigseldefclos_conf_v : v :=
  Closure (merge_env from_labProg_env_241 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: from_labProg_env_242 =
  write «backend_recordtypeconfigseldefclos_conf» backend_recordtypeconfigseldefclos_conf_v from_labProg_env_241 -/
def from_labProg_env_242 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefclos_conf")) backend_recordtypeconfigseldefclos_conf_v
    from_labProg_env_241

/- HOL4: backend_recordtypeconfigseldefbvl_conf_v =
  Closure (merge_env from_labProg_env_242 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v9»))]) -/
def backend_recordtypeconfigseldefbvl_conf_v : v :=
  Closure (merge_env from_labProg_env_242 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: from_labProg_env_243 =
  write «backend_recordtypeconfigseldefbvl_conf» backend_recordtypeconfigseldefbvl_conf_v from_labProg_env_242 -/
def from_labProg_env_243 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefbvl_conf")) backend_recordtypeconfigseldefbvl_conf_v
    from_labProg_env_242

/- HOL4: backend_recordtypeconfigseldefdata_conf_v =
  Closure (merge_env from_labProg_env_243 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v8»))]) -/
def backend_recordtypeconfigseldefdata_conf_v : v :=
  Closure (merge_env from_labProg_env_243 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: from_labProg_env_244 =
  write «backend_recordtypeconfigseldefdata_conf» backend_recordtypeconfigseldefdata_conf_v from_labProg_env_243 -/
def from_labProg_env_244 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefdata_conf")) backend_recordtypeconfigseldefdata_conf_v
    from_labProg_env_243

/- HOL4: backend_recordtypeconfigseldefword_to_word_conf_v =
  Closure (merge_env from_labProg_env_244 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def backend_recordtypeconfigseldefword_to_word_conf_v : v :=
  Closure (merge_env from_labProg_env_244 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: from_labProg_env_245 =
  write «backend_recordtypeconfigseldefword_to_word_conf» backend_recordtypeconfigseldefword_to_word_conf_v
    from_labProg_env_244 -/
def from_labProg_env_245 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefword_to_word_conf"))
    backend_recordtypeconfigseldefword_to_word_conf_v from_labProg_env_244

/- HOL4: backend_recordtypeconfigseldefword_conf_v =
  Closure (merge_env from_labProg_env_245 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def backend_recordtypeconfigseldefword_conf_v : v :=
  Closure (merge_env from_labProg_env_245 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_labProg_env_246 =
  write «backend_recordtypeconfigseldefword_conf» backend_recordtypeconfigseldefword_conf_v from_labProg_env_245 -/
def from_labProg_env_246 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefword_conf")) backend_recordtypeconfigseldefword_conf_v
    from_labProg_env_245

/- HOL4: backend_recordtypeconfigseldefstack_conf_v =
  Closure (merge_env from_labProg_env_246 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def backend_recordtypeconfigseldefstack_conf_v : v :=
  Closure (merge_env from_labProg_env_246 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_labProg_env_247 =
  write «backend_recordtypeconfigseldefstack_conf» backend_recordtypeconfigseldefstack_conf_v from_labProg_env_246 -/
def from_labProg_env_247 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefstack_conf")) backend_recordtypeconfigseldefstack_conf_v
    from_labProg_env_246

/- HOL4: backend_recordtypeconfigseldeflab_conf_v =
  Closure (merge_env from_labProg_env_247 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def backend_recordtypeconfigseldeflab_conf_v : v :=
  Closure (merge_env from_labProg_env_247 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_labProg_env_248 =
  write «backend_recordtypeconfigseldeflab_conf» backend_recordtypeconfigseldeflab_conf_v from_labProg_env_247 -/
def from_labProg_env_248 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldeflab_conf")) backend_recordtypeconfigseldeflab_conf_v
    from_labProg_env_247

/- HOL4: backend_recordtypeconfigseldefsymbols_v =
  Closure (merge_env from_labProg_env_248 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def backend_recordtypeconfigseldefsymbols_v : v :=
  Closure (merge_env from_labProg_env_248 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_labProg_env_249 =
  write «backend_recordtypeconfigseldefsymbols» backend_recordtypeconfigseldefsymbols_v from_labProg_env_248 -/
def from_labProg_env_249 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefsymbols")) backend_recordtypeconfigseldefsymbols_v
    from_labProg_env_248

/- HOL4: backend_recordtypeconfigseldeftap_conf_v =
  Closure (merge_env from_labProg_env_249 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def backend_recordtypeconfigseldeftap_conf_v : v :=
  Closure (merge_env from_labProg_env_249 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_labProg_env_250 =
  write «backend_recordtypeconfigseldeftap_conf» backend_recordtypeconfigseldeftap_conf_v from_labProg_env_249 -/
def from_labProg_env_250 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldeftap_conf")) backend_recordtypeconfigseldeftap_conf_v
    from_labProg_env_249

/- HOL4: backend_recordtypeconfigseldefexported_v =
  Closure (merge_env from_labProg_env_250 (merge_env from_labProg_env init_env)) «v12»
    (Mat (Var (Short «v12»))
       [(Pcon (SOME (Short «Recordtypeconfig_10»))
           [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
            Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def backend_recordtypeconfigseldefexported_v : v :=
  Closure (merge_env from_labProg_env_250 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Mat (Ident («namespace».Short (implode (lit "v12"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
              Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_labProg_env_251 =
  write «backend_recordtypeconfigseldefexported» backend_recordtypeconfigseldefexported_v from_labProg_env_250 -/
def from_labProg_env_251 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefexported")) backend_recordtypeconfigseldefexported_v
    from_labProg_env_250

/- HOL4: backend_recordtypeconfigseldefsource_conf_fupd_v =
  Closure (merge_env from_labProg_env_251 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [App Opapp [Var (Short «v12»); Var (Short «v11»)]; Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefsource_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_251 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_252 =
  write «backend_recordtypeconfigseldefsource_conf_fupd» backend_recordtypeconfigseldefsource_conf_fupd_v
    from_labProg_env_251 -/
def from_labProg_env_252 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefsource_conf_fupd"))
    backend_recordtypeconfigseldefsource_conf_fupd_v from_labProg_env_251

/- HOL4: backend_recordtypeconfigseldefclos_conf_fupd_v =
  Closure (merge_env from_labProg_env_252 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); App Opapp [Var (Short «v12»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefclos_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_252 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_253 =
  write «backend_recordtypeconfigseldefclos_conf_fupd» backend_recordtypeconfigseldefclos_conf_fupd_v
    from_labProg_env_252 -/
def from_labProg_env_253 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefclos_conf_fupd")) backend_recordtypeconfigseldefclos_conf_fupd_v
    from_labProg_env_252

/- HOL4: backend_recordtypeconfigseldefbvl_conf_fupd_v =
  Closure (merge_env from_labProg_env_253 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); App Opapp [Var (Short «v12»); Var (Short «v9»)]; Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefbvl_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_253 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_254 =
  write «backend_recordtypeconfigseldefbvl_conf_fupd» backend_recordtypeconfigseldefbvl_conf_fupd_v
    from_labProg_env_253 -/
def from_labProg_env_254 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefbvl_conf_fupd")) backend_recordtypeconfigseldefbvl_conf_fupd_v
    from_labProg_env_253

/- HOL4: backend_recordtypeconfigseldefdata_conf_fupd_v =
  Closure (merge_env from_labProg_env_254 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); App Opapp [Var (Short «v12»); Var (Short «v8»)];
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefdata_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_254 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_255 =
  write «backend_recordtypeconfigseldefdata_conf_fupd» backend_recordtypeconfigseldefdata_conf_fupd_v
    from_labProg_env_254 -/
def from_labProg_env_255 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefdata_conf_fupd")) backend_recordtypeconfigseldefdata_conf_fupd_v
    from_labProg_env_254

/- HOL4: backend_recordtypeconfigseldefword_to_word_conf_fupd_v =
  Closure (merge_env from_labProg_env_255 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               App Opapp [Var (Short «v12»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefword_to_word_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_255 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_256 =
  write «backend_recordtypeconfigseldefword_to_word_conf_fupd» backend_recordtypeconfigseldefword_to_word_conf_fupd_v
    from_labProg_env_255 -/
def from_labProg_env_256 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefword_to_word_conf_fupd"))
    backend_recordtypeconfigseldefword_to_word_conf_fupd_v from_labProg_env_255

/- HOL4: backend_recordtypeconfigseldefword_conf_fupd_v =
  Closure (merge_env from_labProg_env_256 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               App Opapp [Var (Short «v12»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefword_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_256 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_257 =
  write «backend_recordtypeconfigseldefword_conf_fupd» backend_recordtypeconfigseldefword_conf_fupd_v
    from_labProg_env_256 -/
def from_labProg_env_257 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefword_conf_fupd")) backend_recordtypeconfigseldefword_conf_fupd_v
    from_labProg_env_256

/- HOL4: backend_recordtypeconfigseldefstack_conf_fupd_v =
  Closure (merge_env from_labProg_env_257 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); App Opapp [Var (Short «v12»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefstack_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_257 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_258 =
  write «backend_recordtypeconfigseldefstack_conf_fupd» backend_recordtypeconfigseldefstack_conf_fupd_v
    from_labProg_env_257 -/
def from_labProg_env_258 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefstack_conf_fupd")) backend_recordtypeconfigseldefstack_conf_fupd_v
    from_labProg_env_257

/- HOL4: backend_recordtypeconfigseldeflab_conf_fupd_v =
  Closure (merge_env from_labProg_env_258 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v12»); Var (Short «v4»)]; Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldeflab_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_258 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_259 =
  write «backend_recordtypeconfigseldeflab_conf_fupd» backend_recordtypeconfigseldeflab_conf_fupd_v
    from_labProg_env_258 -/
def from_labProg_env_259 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldeflab_conf_fupd")) backend_recordtypeconfigseldeflab_conf_fupd_v
    from_labProg_env_258

/- HOL4: backend_recordtypeconfigseldefsymbols_fupd_v =
  Closure (merge_env from_labProg_env_259 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v12»); Var (Short «v3»)];
               Var (Short «v2»); Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldefsymbols_fupd_v : v :=
  Closure (merge_env from_labProg_env_259 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_260 =
  write «backend_recordtypeconfigseldefsymbols_fupd» backend_recordtypeconfigseldefsymbols_fupd_v
    from_labProg_env_259 -/
def from_labProg_env_260 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefsymbols_fupd")) backend_recordtypeconfigseldefsymbols_fupd_v
    from_labProg_env_259

/- HOL4: backend_recordtypeconfigseldeftap_conf_fupd_v =
  Closure (merge_env from_labProg_env_260 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v12»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def backend_recordtypeconfigseldeftap_conf_fupd_v : v :=
  Closure (merge_env from_labProg_env_260 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_labProg_env_261 =
  write «backend_recordtypeconfigseldeftap_conf_fupd» backend_recordtypeconfigseldeftap_conf_fupd_v
    from_labProg_env_260 -/
def from_labProg_env_261 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldeftap_conf_fupd")) backend_recordtypeconfigseldeftap_conf_fupd_v
    from_labProg_env_260

/- HOL4: backend_recordtypeconfigseldefexported_fupd_v =
  Closure (merge_env from_labProg_env_261 (merge_env from_labProg_env init_env)) «v12»
    (Fun «v13»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Recordtypeconfig_10»))
              [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»;
               Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeconfig_10»))
              [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v12»); Var (Short «v1»)]])])) -/
def backend_recordtypeconfigseldefexported_fupd_v : v :=
  Closure (merge_env from_labProg_env_261 (merge_env from_labProg_env init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeconfig_10"))))
              [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_labProg_env_262 =
  write «backend_recordtypeconfigseldefexported_fupd» backend_recordtypeconfigseldefexported_fupd_v
    from_labProg_env_261 -/
def from_labProg_env_262 : sem_env v :=
  write (implode (lit "backend_recordtypeconfigseldefexported_fupd")) backend_recordtypeconfigseldefexported_fupd_v
    from_labProg_env_261

/- HOL4: backend_attach_bitmaps_v =
  Closure (merge_env from_labProg_env_262 (merge_env from_labProg_env init_env)) «v4»
    (Fun «v5»
       (Fun «v6»
          (Mat (Var (Short «v6»))
             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «Some»)) [Pvar «v3»],
               Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   Con (SOME (Short «Some»))
                     [Con NONE
                        [Var (Short «v2»);
                         Con NONE
                           [Var (Short «v5»);
                            App Opapp
                              [App Opapp
                                 [Var (Short «backend_recordtypeconfigseldeflab_conf_fupd»);
                                  App Opapp [Var (Short «const»); Var (Short «v1»)]];
                               App Opapp
                                 [App Opapp
                                    [Var (Short «backend_recordtypeconfigseldefsymbols_fupd»);
                                     App Opapp
                                       [Var (Short «const»);
                                        App Opapp
                                          [Var (Short «lab_to_target_recordtypeconfigseldefsec_pos_len»);
                                           Var (Short «v1»)]]]; Var (Short «v4»)]]]]])])]))) -/
def backend_attach_bitmaps_v : v :=
  Closure (merge_env from_labProg_env_262 (merge_env from_labProg_env init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v5"))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "backend_recordtypeconfigseldeflab_conf_fupd"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "const"))),
                                            Ident («namespace».Short (implode (lit "v1")))]],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "backend_recordtypeconfigseldefsymbols_fupd"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode
                                                          (lit "lab_to_target_recordtypeconfigseldefsec_pos_len"))),
                                                    Ident («namespace».Short (implode (lit "v1")))]]],
                                        Ident («namespace».Short (implode (lit "v4")))]]]]])])])))

/- HOL4: from_labProg_env_263 = write «backend_attach_bitmaps» backend_attach_bitmaps_v from_labProg_env_262 -/
def from_labProg_env_263 : sem_env v :=
  write (implode (lit "backend_attach_bitmaps")) backend_attach_bitmaps_v from_labProg_env_262

/- HOL4: backend_from_lab_v =
  Closure (merge_env from_labProg_env_263 (merge_env from_labProg_env init_env)) «v1»
    (Fun «v3»
       (Fun «v4»
          (Fun «v2»
             (App Opapp
                [App Opapp [App Opapp [Var (Short «backend_attach_bitmaps»); Var (Short «v3»)]; Var (Short «v2»)];
                 App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «lab_to_target_compile»); Var (Short «v1»)];
                       App Opapp [Var (Short «backend_recordtypeconfigseldeflab_conf»); Var (Short «v3»)]];
                    Var (Short «v4»)]])))) -/
def backend_from_lab_v : v :=
  Closure (merge_env from_labProg_env_263 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v2"))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "backend_attach_bitmaps"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v2")))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "lab_to_target_compile"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "backend_recordtypeconfigseldeflab_conf"))),
                          Ident («namespace».Short (implode (lit "v3")))]],
                  Ident («namespace».Short (implode (lit "v4")))]]))))

/- HOL4: from_labProg_env_264 = write «backend_from_lab» backend_from_lab_v from_labProg_env_263 -/
def from_labProg_env_264 : sem_env v :=
  write (implode (lit "backend_from_lab")) backend_from_lab_v from_labProg_env_263

/- HOL4: preslang_num_to_hex_v =
  Recclosure (merge_env from_labProg_env_264 (merge_env from_labProg_env init_env))
    [(«preslang_num_to_hex»,«v1»,
      App ListAppend
        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Con (SOME (Short «[]»)) [])
           (App Opapp
              [Var (Short «preslang_num_to_hex»); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 16)]]);
         App Opapp
           [Var (Long «explorerProg» (Short «num_to_hex_digit»));
            App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 16)]]])] «preslang_num_to_hex» -/
def preslang_num_to_hex_v : v :=
  Recclosure (merge_env from_labProg_env_264 (merge_env from_labProg_env init_env))
    [(implode (lit "preslang_num_to_hex"), implode (lit "v1"),
        App ListAppend
          [If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
              (Con (some («namespace».Short (implode (lit "[]")))) [])
              (App Opapp
                [Ident («namespace».Short (implode (lit "preslang_num_to_hex"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))]]),
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "num_to_hex_digit")))),
                App (Arith (ast.Mod RoundDown) IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))]]])]
    (implode (lit "preslang_num_to_hex"))

/- HOL4: from_labProg_env_265 = write «preslang_num_to_hex» preslang_num_to_hex_v from_labProg_env_264 -/
def from_labProg_env_265 : sem_env v :=
  write (implode (lit "preslang_num_to_hex")) preslang_num_to_hex_v from_labProg_env_264

/- HOL4: preslang_word_to_display_v =
  Closure (merge_env from_labProg_env_265 (merge_env from_labProg_env init_env)) «v1»
    (App Opapp
       [Var (Long «explorerProg» (Short «empty_item»));
        App Opapp [Var (Long «explorerProg» (Short «num_to_hex_mlstring»)); Var (Short «v1»)]]) -/
def preslang_word_to_display_v : v :=
  Closure (merge_env from_labProg_env_265 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
        App Opapp
          [Ident
              («namespace».Long (implode (lit "explorerProg"))
                («namespace».Short (implode (lit "num_to_hex_mlstring")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_labProg_env_266 = write «preslang_word_to_display» preslang_word_to_display_v from_labProg_env_265 -/
def from_labProg_env_266 : sem_env v :=
  write (implode (lit "preslang_word_to_display")) preslang_word_to_display_v from_labProg_env_265

/- HOL4: preslang_item_with_word_v =
  Closure (merge_env from_labProg_env_266 (merge_env from_labProg_env init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «Item»)))
          [Con (SOME (Short «None»)) []; Var (Short «v2»);
           Con (SOME (Short «::»))
             [App Opapp [Var (Short «preslang_word_to_display»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]])) -/
def preslang_item_with_word_v : v :=
  Closure (merge_env from_labProg_env_266 (merge_env from_labProg_env init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
        [Con (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2"))),
          Con (some («namespace».Short (implode (lit "::"))))
            [App Opapp
                [Ident («namespace».Short (implode (lit "preslang_word_to_display"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: from_labProg_env_267 = write «preslang_item_with_word» preslang_item_with_word_v from_labProg_env_266 -/
def from_labProg_env_267 : sem_env v :=
  write (implode (lit "preslang_item_with_word")) preslang_item_with_word_v from_labProg_env_266

/- HOL4: preslang_asm_binop_to_display_v =
  Closure (merge_env from_labProg_env_267 (merge_env from_labProg_env init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Add»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Add»)]);
        (Pcon (SOME (Short «Sub»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Sub»)]);
        (Pcon (SOME (Short «And»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «And»)]);
        (Pcon (SOME (Short «Or»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Or»)]);
        (Pcon (SOME (Short «Xor»)) [],App Opapp [Var (Long «explorerProg» (Short «empty_item»)); Lit (StrLit «Xor»)])]) -/
def preslang_asm_binop_to_display_v : v :=
  Closure (merge_env from_labProg_env_267 (merge_env from_labProg_env init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Add")))]),
        (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Sub")))]),
        (Pcon (some («namespace».Short (implode (lit "And")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "And")))]),
        (Pcon (some («namespace».Short (implode (lit "Or")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Or")))]),
        (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
          App Opapp
            [Ident («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "empty_item")))),
              Lit (StrLit (implode (lit "Xor")))])])

/- HOL4: from_labProg_env_268 =
  write «preslang_asm_binop_to_display» preslang_asm_binop_to_display_v from_labProg_env_267 -/
def from_labProg_env_268 : sem_env v :=
  write (implode (lit "preslang_asm_binop_to_display")) preslang_asm_binop_to_display_v from_labProg_env_267

/- HOL4: preslang_asm_reg_imm_to_display_v =
  Closure (merge_env from_labProg_env_268 (merge_env from_labProg_env init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
         App Opapp [App Opapp [Var (Long «explorerProg» (Short «item_with_num»)); Lit (StrLit «Reg»)]; Var (Short «v1»)]);
        (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],
         Con (SOME (Long «explorerProg» (Short «Item»)))
           [Con (SOME (Short «None»)) []; Lit (StrLit «Imm»);
            Con (SOME (Short «::»))
              [App Opapp [Var (Long «explorerProg» (Short «int_to_display»)); Var (Short «v2»)];
               Con (SOME (Short «[]»)) []]])]) -/
def preslang_asm_reg_imm_to_display_v : v :=
  Closure (merge_env from_labProg_env_268 (merge_env from_labProg_env init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "item_with_num")))),
                  Lit (StrLit (implode (lit "Reg")))],
              Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Item")))))
            [Con (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "Imm"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "int_to_display")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_labProg_env_269 =
  write «preslang_asm_reg_imm_to_display» preslang_asm_reg_imm_to_display_v from_labProg_env_268 -/
def from_labProg_env_269 : sem_env v :=
  write (implode (lit "preslang_asm_reg_imm_to_display")) preslang_asm_reg_imm_to_display_v from_labProg_env_268

end from_labProg
