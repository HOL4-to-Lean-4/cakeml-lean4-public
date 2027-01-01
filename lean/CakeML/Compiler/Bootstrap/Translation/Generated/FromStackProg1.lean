import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.FromStackProg
import CakeML.Compiler.Encoders.Asm.Asm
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
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_stackProg
open HOL
open ag32Prog (ASM_ADDR_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open asm (addr binop cmp inst memop reg_imm)
open ast (Andalso App Arith Compare Con Equality FromTo Fun Ident IntLit IntT Leq Let ListAppend Lit Log Lsr Lt Mat Opapp Orelse Pcon Pvar RoundDown Shift StrLit Strcat Test W8 Word8 WordT arith div_round exp lop op opb pat prim_type shift test word_size)
open backend_common (data_num_stubs stack_num_stubs word_num_stubs)
open bvl_to_bvi (AllocGlobal_location InitGlobals_location)
open from_labProg (from_labProg_env_280)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE STRING_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open stackLang (Alloc AllocSize BitmapBase BitmapBuffer BitmapBufferEnd BitmapLoad Break Call CodeBuffer CodeBufferEnd Continue CurrHeap DataBufferWrite EndOfHeap FFI GenStart Get GlobReal Globals Halt Handler HeapLength Inst Install JumpLower LocValue Loop NextFree OpCurrHeap OtherHeap ProgStart Raise RawCall Return Set ShMemOp Skip StackAlloc StackFree StackGetSize StackLoad StackLoadAny StackSetSize StackStore StackStoreAny StoreConsts Temp Tick TriggerGC gc_stub_location prog store_name)
open stack_remove (max_stack_alloc stack_err_lab store_list)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: stack_to_lab_is_gen_gc_v =
  Closure (merge_env empty_env (merge_env from_labProg_env_280 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Long «from_labProg» (Short «None_1»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «from_labProg» (Short «Simple»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «from_labProg» (Short «Generational»))) [Pvar «v1»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def stack_to_lab_is_gen_gc_v : v :=
  Closure (merge_env empty_env (merge_env from_labProg_env_280 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "None_1"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Simple"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon
            (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Generational")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_stackProg_env = write «stack_to_lab_is_gen_gc» stack_to_lab_is_gen_gc_v empty_env -/
def from_stackProg_env : sem_env v :=
  write (implode (lit "stack_to_lab_is_gen_gc")) stack_to_lab_is_gen_gc_v empty_env

/- HOL4: from_stackProg_env_0 =
  write_cons «Temp» (1,TypeStamp «Temp» 133 17)
    (write_cons «Bitmapbufferend» (0,TypeStamp «Bitmapbufferend» 133 16)
       (write_cons «Bitmapbuffer» (0,TypeStamp «Bitmapbuffer» 133 15)
          (write_cons «Codebufferend» (0,TypeStamp «Codebufferend» 133 14)
             (write_cons «Codebuffer» (0,TypeStamp «Codebuffer» 133 13)
                (write_cons «Genstart» (0,TypeStamp «Genstart» 133 12)
                   (write_cons «Handler» (0,TypeStamp «Handler» 133 11)
                      (write_cons «Globreal» (0,TypeStamp «Globreal» 133 10)
                         (write_cons «Globals» (0,TypeStamp «Globals» 133 9)
                            (write_cons «Allocsize» (0,TypeStamp «Allocsize» 133 8)
                               (write_cons «Otherheap» (0,TypeStamp «Otherheap» 133 7)
                                  (write_cons «Currheap» (0,TypeStamp «Currheap» 133 6)
                                     (write_cons «Bitmapbase» (0,TypeStamp «Bitmapbase» 133 5)
                                        (write_cons «Progstart» (0,TypeStamp «Progstart» 133 4)
                                           (write_cons «Heaplength» (0,TypeStamp «Heaplength» 133 3)
                                              (write_cons «Triggergc» (0,TypeStamp «Triggergc» 133 2)
                                                 (write_cons «Endofheap» (0,TypeStamp «Endofheap» 133 1)
                                                    (write_cons «Nextfree» (0,TypeStamp «Nextfree» 133 0)
                                                       from_stackProg_env))))))))))))))))) -/
def from_stackProg_env_0 : sem_env v :=
  write_cons (implode (lit "Temp")) (1, TypeStamp (implode (lit "Temp")) 133 17)
    (write_cons (implode (lit "Bitmapbufferend")) (0, TypeStamp (implode (lit "Bitmapbufferend")) 133 16)
      (write_cons (implode (lit "Bitmapbuffer")) (0, TypeStamp (implode (lit "Bitmapbuffer")) 133 15)
        (write_cons (implode (lit "Codebufferend")) (0, TypeStamp (implode (lit "Codebufferend")) 133 14)
          (write_cons (implode (lit "Codebuffer")) (0, TypeStamp (implode (lit "Codebuffer")) 133 13)
            (write_cons (implode (lit "Genstart")) (0, TypeStamp (implode (lit "Genstart")) 133 12)
              (write_cons (implode (lit "Handler")) (0, TypeStamp (implode (lit "Handler")) 133 11)
                (write_cons (implode (lit "Globreal")) (0, TypeStamp (implode (lit "Globreal")) 133 10)
                  (write_cons (implode (lit "Globals")) (0, TypeStamp (implode (lit "Globals")) 133 9)
                    (write_cons (implode (lit "Allocsize")) (0, TypeStamp (implode (lit "Allocsize")) 133 8)
                      (write_cons (implode (lit "Otherheap")) (0, TypeStamp (implode (lit "Otherheap")) 133 7)
                        (write_cons (implode (lit "Currheap")) (0, TypeStamp (implode (lit "Currheap")) 133 6)
                          (write_cons (implode (lit "Bitmapbase")) (0, TypeStamp (implode (lit "Bitmapbase")) 133 5)
                            (write_cons (implode (lit "Progstart")) (0, TypeStamp (implode (lit "Progstart")) 133 4)
                              (write_cons (implode (lit "Heaplength")) (0, TypeStamp (implode (lit "Heaplength")) 133 3)
                                (write_cons (implode (lit "Triggergc")) (0, TypeStamp (implode (lit "Triggergc")) 133 2)
                                  (write_cons (implode (lit "Endofheap"))
                                    (0, TypeStamp (implode (lit "Endofheap")) 133 1)
                                    (write_cons (implode (lit "Nextfree"))
                                      (0, TypeStamp (implode (lit "Nextfree")) 133 0)
                                      from_stackProg_env)))))))))))))))))

/- HOL4: from_stackProg_env_1 =
  write_cons «Halt» (1,TypeStamp «Halt» 134 32)
    (write_cons «Bitmapload» (2,TypeStamp «Bitmapload» 134 31)
       (write_cons «Stacksetsize» (1,TypeStamp «Stacksetsize» 134 30)
          (write_cons «Stackgetsize» (1,TypeStamp «Stackgetsize» 134 29)
             (write_cons «Stackloadany» (2,TypeStamp «Stackloadany» 134 28)
                (write_cons «Stackload» (2,TypeStamp «Stackload» 134 27)
                   (write_cons «Stackstoreany» (2,TypeStamp «Stackstoreany» 134 26)
                      (write_cons «Stackstore» (2,TypeStamp «Stackstore» 134 25)
                         (write_cons «Stackfree» (1,TypeStamp «Stackfree» 134 24)
                            (write_cons «Stackalloc» (1,TypeStamp «Stackalloc» 134 23)
                               (write_cons «Rawcall» (1,TypeStamp «Rawcall» 134 22)
                                  (write_cons «Databufferwrite» (2,TypeStamp «Databufferwrite» 134 21)
                                     (write_cons «Shmemop» (3,TypeStamp «Shmemop» 134 20)
                                        (write_cons «Install» (6,TypeStamp «Install» 134 19)
                                           (write_cons «Locvalue» (3,TypeStamp «Locvalue» 134 18)
                                              (write_cons «Tick» (0,TypeStamp «Tick» 134 17)
                                                 (write_cons «Ffi» (6,TypeStamp «Ffi» 134 16)
                                                    (write_cons «Continue» (1,TypeStamp «Continue» 134 15)
                                                       (write_cons «Break» (1,TypeStamp «Break» 134 14)
                                                          (write_cons «Return_1» (1,TypeStamp «Return_1» 134 13)
                                                             (write_cons «Raise» (1,TypeStamp «Raise» 134 12)
                                                                (write_cons «Storeconsts»
                                                                   (3,TypeStamp «Storeconsts» 134 11)
                                                                   (write_cons «Alloc» (1,TypeStamp «Alloc» 134 10)
                                                                      (write_cons «Jumplower»
                                                                         (3,TypeStamp «Jumplower» 134 9)
                                                                         (write_cons «Loop» (1,TypeStamp «Loop» 134 8)
                                                                            (write_cons «If» (5,TypeStamp «If» 134 7)
                                                                               (write_cons «Seq»
                                                                                  (2,TypeStamp «Seq» 134 6)
                                                                                  (write_cons «Call_1»
                                                                                     (3,TypeStamp «Call_1» 134 5)
                                                                                     (write_cons «Opcurrheap»
                                                                                        (3,TypeStamp «Opcurrheap» 134 4)
                                                                                        (write_cons «Set»
                                                                                           (2,TypeStamp «Set» 134 3)
                                                                                           (write_cons «Get»
                                                                                              (2,TypeStamp «Get» 134 2)
                                                                                              (write_cons «Inst_1»
                                                                                                 (1,
                                                                                                  TypeStamp «Inst_1» 134
                                                                                                    1)
                                                                                                 (write_cons «Skip_1»
                                                                                                    (0,
                                                                                                     TypeStamp «Skip_1»
                                                                                                       134 0)
                                                                                                    from_stackProg_env_0)))))))))))))))))))))))))))))))) -/
def from_stackProg_env_1 : sem_env v :=
  write_cons (implode (lit "Halt")) (1, TypeStamp (implode (lit "Halt")) 134 32)
    (write_cons (implode (lit "Bitmapload")) (2, TypeStamp (implode (lit "Bitmapload")) 134 31)
      (write_cons (implode (lit "Stacksetsize")) (1, TypeStamp (implode (lit "Stacksetsize")) 134 30)
        (write_cons (implode (lit "Stackgetsize")) (1, TypeStamp (implode (lit "Stackgetsize")) 134 29)
          (write_cons (implode (lit "Stackloadany")) (2, TypeStamp (implode (lit "Stackloadany")) 134 28)
            (write_cons (implode (lit "Stackload")) (2, TypeStamp (implode (lit "Stackload")) 134 27)
              (write_cons (implode (lit "Stackstoreany")) (2, TypeStamp (implode (lit "Stackstoreany")) 134 26)
                (write_cons (implode (lit "Stackstore")) (2, TypeStamp (implode (lit "Stackstore")) 134 25)
                  (write_cons (implode (lit "Stackfree")) (1, TypeStamp (implode (lit "Stackfree")) 134 24)
                    (write_cons (implode (lit "Stackalloc")) (1, TypeStamp (implode (lit "Stackalloc")) 134 23)
                      (write_cons (implode (lit "Rawcall")) (1, TypeStamp (implode (lit "Rawcall")) 134 22)
                        (write_cons (implode (lit "Databufferwrite"))
                          (2, TypeStamp (implode (lit "Databufferwrite")) 134 21)
                          (write_cons (implode (lit "Shmemop")) (3, TypeStamp (implode (lit "Shmemop")) 134 20)
                            (write_cons (implode (lit "Install")) (6, TypeStamp (implode (lit "Install")) 134 19)
                              (write_cons (implode (lit "Locvalue")) (3, TypeStamp (implode (lit "Locvalue")) 134 18)
                                (write_cons (implode (lit "Tick")) (0, TypeStamp (implode (lit "Tick")) 134 17)
                                  (write_cons (implode (lit "Ffi")) (6, TypeStamp (implode (lit "Ffi")) 134 16)
                                    (write_cons (implode (lit "Continue"))
                                      (1, TypeStamp (implode (lit "Continue")) 134 15)
                                      (write_cons (implode (lit "Break")) (1, TypeStamp (implode (lit "Break")) 134 14)
                                        (write_cons (implode (lit "Return_1"))
                                          (1, TypeStamp (implode (lit "Return_1")) 134 13)
                                          (write_cons (implode (lit "Raise"))
                                            (1, TypeStamp (implode (lit "Raise")) 134 12)
                                            (write_cons (implode (lit "Storeconsts"))
                                              (3, TypeStamp (implode (lit "Storeconsts")) 134 11)
                                              (write_cons (implode (lit "Alloc"))
                                                (1, TypeStamp (implode (lit "Alloc")) 134 10)
                                                (write_cons (implode (lit "Jumplower"))
                                                  (3, TypeStamp (implode (lit "Jumplower")) 134 9)
                                                  (write_cons (implode (lit "Loop"))
                                                    (1, TypeStamp (implode (lit "Loop")) 134 8)
                                                    (write_cons (implode (lit "If"))
                                                      (5, TypeStamp (implode (lit "If")) 134 7)
                                                      (write_cons (implode (lit "Seq"))
                                                        (2, TypeStamp (implode (lit "Seq")) 134 6)
                                                        (write_cons (implode (lit "Call_1"))
                                                          (3, TypeStamp (implode (lit "Call_1")) 134 5)
                                                          (write_cons (implode (lit "Opcurrheap"))
                                                            (3, TypeStamp (implode (lit "Opcurrheap")) 134 4)
                                                            (write_cons (implode (lit "Set"))
                                                              (2, TypeStamp (implode (lit "Set")) 134 3)
                                                              (write_cons (implode (lit "Get"))
                                                                (2, TypeStamp (implode (lit "Get")) 134 2)
                                                                (write_cons (implode (lit "Inst_1"))
                                                                  (1, TypeStamp (implode (lit "Inst_1")) 134 1)
                                                                  (write_cons (implode (lit "Skip_1"))
                                                                    (0, TypeStamp (implode (lit "Skip_1")) 134 0)
                                                                    from_stackProg_env_0))))))))))))))))))))))))))))))))

/- HOL4: stack_rawcall_dest_case_v =
  Closure (merge_env from_stackProg_env_1 (merge_env from_labProg_env_280 init_env)) «v13»
    (Fun «v14»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Stackfree»)) [Pvar «v9»],
            Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «Call_1»))
                  [Pcon (SOME (Short «None»)) []; Pcon (SOME (Short «Inl»)) [Pvar «v5»]; Pcon (SOME (Short «None»)) []],
                Con (SOME (Short «Some»)) [Con NONE [Var (Short «v9»); Var (Short «v5»)]]);
               (Pvar «v8»,Con (SOME (Short «None»)) [])]); (Pvar «v12»,Con (SOME (Short «None»)) [])])) -/
def stack_rawcall_dest_case_v : v :=
  Closure (merge_env from_stackProg_env_1 (merge_env from_labProg_env_280 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Stackfree")))) [Pvar (implode (lit "v9"))],
            Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "Call_1"))))
                    [Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                      Pcon (some («namespace».Short (implode (lit "None")))) []],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pvar (implode (lit "v8")), Con (some («namespace».Short (implode (lit "None")))) [])]),
          (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])]))

/- HOL4: from_stackProg_env_2 = write «stack_rawcall_dest_case» stack_rawcall_dest_case_v from_stackProg_env_1 -/
def from_stackProg_env_2 : sem_env v :=
  write (implode (lit "stack_rawcall_dest_case")) stack_rawcall_dest_case_v from_stackProg_env_1

/- HOL4: stack_rawcall_comp_seq_v =
  Closure (merge_env from_stackProg_env_2 (merge_env from_labProg_env_280 init_env)) «v7»
    (Fun «v8»
       (Fun «v6»
          (Fun «v5»
             (Mat (App Opapp [App Opapp [Var (Short «stack_rawcall_dest_case»); Var (Short «v7»)]; Var (Short «v8»)])
                [(Pcon (SOME (Short «None»)) [],Var (Short «v5»));
                 (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                  Mat (Var (Short «v4»))
                    [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                      Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v6»)])
                        [(Pcon (SOME (Short «None»)) [],Var (Short «v5»));
                         (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                          If (App (Test Equal IntT) [Var (Short «v1»); Var (Short «v3»)])
                            (Con (SOME (Short «Rawcall»)) [Var (Short «v2»)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v3»)])
                               (Con (SOME (Short «Seq»))
                                  [Con (SOME (Short «Stackfree»))
                                     [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Var (Short «v1»)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))];
                                   Con (SOME (Short «Rawcall»)) [Var (Short «v2»)]])
                               (Con (SOME (Short «Seq»))
                                  [Con (SOME (Short «Tick»)) [];
                                   Con (SOME (Short «Seq»))
                                     [Con (SOME (Short «Stackalloc»))
                                        [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v3»)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))];
                                      Con (SOME (Short «Rawcall»)) [Var (Short «v2»)]]])))])])])))) -/
def stack_rawcall_comp_seq_v : v :=
  Closure (merge_env from_stackProg_env_2 (merge_env from_labProg_env_280 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v5"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "stack_rawcall_dest_case"))),
                    Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v8")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Ident («namespace».Short (implode (lit "v5")))),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v6")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Ident («namespace».Short (implode (lit "v5")))),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            ast.If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  Ident («namespace».Short (implode (lit "v3")))])
                              (Con (some («namespace».Short (implode (lit "Rawcall"))))
                                [Ident («namespace».Short (implode (lit "v2")))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v3")))])
                                (Con (some («namespace».Short (implode (lit "Seq"))))
                                  [Con (some («namespace».Short (implode (lit "Stackfree"))))
                                      [Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Ident («namespace».Short (implode (lit "v1")))])
                                          (ast.If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Con (some («namespace».Short (implode (lit "Rawcall"))))
                                      [Ident («namespace».Short (implode (lit "v2")))]])
                                (Con (some («namespace».Short (implode (lit "Seq"))))
                                  [Con (some («namespace».Short (implode (lit "Tick")))) [],
                                    Con (some («namespace».Short (implode (lit "Seq"))))
                                      [Con (some («namespace».Short (implode (lit "Stackalloc"))))
                                          [Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Ident («namespace».Short (implode (lit "v3")))])
                                              (ast.If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Con (some («namespace».Short (implode (lit "Rawcall"))))
                                          [Ident («namespace».Short (implode (lit "v2")))]]])))])])]))))

/- HOL4: from_stackProg_env_3 = write «stack_rawcall_comp_seq» stack_rawcall_comp_seq_v from_stackProg_env_2 -/
def from_stackProg_env_3 : sem_env v :=
  write (implode (lit "stack_rawcall_comp_seq")) stack_rawcall_comp_seq_v from_stackProg_env_2

/- HOL4: stack_rawcall_seq_stack_alloc_v =
  Closure (merge_env from_stackProg_env_3 (merge_env from_labProg_env_280 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Seq»)) [Pcon (SOME (Short «Stackalloc»)) [Pvar «v8»]; Pvar «v7»],
         Con (SOME (Short «Some»)) [Var (Short «v8»)]); (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def stack_rawcall_seq_stack_alloc_v : v :=
  Closure (merge_env from_stackProg_env_3 (merge_env from_labProg_env_280 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Seq"))))
            [Pcon (some («namespace».Short (implode (lit "Stackalloc")))) [Pvar (implode (lit "v8"))],
              Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v8")))]),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_stackProg_env_4 =
  write «stack_rawcall_seq_stack_alloc» stack_rawcall_seq_stack_alloc_v from_stackProg_env_3 -/
def from_stackProg_env_4 : sem_env v :=
  write (implode (lit "stack_rawcall_seq_stack_alloc")) stack_rawcall_seq_stack_alloc_v from_stackProg_env_3

/- HOL4: stack_rawcall_collect_info_v =
  Recclosure (merge_env from_stackProg_env_4 (merge_env from_labProg_env_280 init_env))
    [(«stack_rawcall_collect_info»,«v8»,
      Fun «v9»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v9»));
            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
             Mat (Var (Short «v7»))
               [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                 Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                     App Opapp
                       [App Opapp [Var (Short «stack_rawcall_collect_info»); Var (Short «v6»)];
                        Mat (App Opapp [Var (Short «stack_rawcall_seq_stack_alloc»); Var (Short «v3»)])
                          [(Pcon (SOME (Short «None»)) [],Var (Short «v9»));
                           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v1»)];
                               Var (Short «v9»)])]])])])]))] «stack_rawcall_collect_info» -/
def stack_rawcall_collect_info_v : v :=
  Recclosure (merge_env from_stackProg_env_4 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_rawcall_collect_info"), implode (lit "v8"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v9")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                        [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "stack_rawcall_collect_info"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_rawcall_seq_stack_alloc"))),
                                      Ident («namespace».Short (implode (lit "v3")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Ident («namespace».Short (implode (lit "v9")))),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v9")))])]])])])]))]
    (implode (lit "stack_rawcall_collect_info"))

/- HOL4: from_stackProg_env_5 = write «stack_rawcall_collect_info» stack_rawcall_collect_info_v from_stackProg_env_4 -/
def from_stackProg_env_5 : sem_env v :=
  write (implode (lit "stack_rawcall_collect_info")) stack_rawcall_collect_info_v from_stackProg_env_4

/- HOL4: stack_rawcall_comp_v =
  Recclosure (merge_env from_stackProg_env_5 (merge_env from_labProg_env_280 init_env))
    [(«stack_rawcall_comp»,«v115»,
      Fun «v116»
        (Mat (Var (Short «v116»))
           [(Pcon (SOME (Short «Seq»)) [Pvar «v8»; Pvar «v7»],
             App Opapp
               [App Opapp
                  [App Opapp [App Opapp [Var (Short «stack_rawcall_comp_seq»); Var (Short «v8»)]; Var (Short «v7»)];
                   Var (Short «v115»)];
                Con (SOME (Short «Seq»))
                  [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v8»)];
                   App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v7»)]]]);
            (Pcon (SOME (Short «If»)) [Pvar «v35»; Pvar «v33»; Pvar «v31»; Pvar «v29»; Pvar «v28»],
             Con (SOME (Short «If»))
               [Var (Short «v35»); Var (Short «v33»); Var (Short «v31»);
                App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v29»)];
                App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v28»)]]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v39»],
             Con (SOME (Short «Loop»))
               [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v39»)]]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE [Pvar «v65»; Pcon NONE [Pvar «v63»; Pcon NONE [Pvar «v61»; Pvar «v59»]]]]; Pvar «v58»;
                Pcon (SOME (Short «None»)) []],
             Con (SOME (Short «Call_1»))
               [Con (SOME (Short «Some»))
                  [Con NONE
                     [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v65»)];
                      Con NONE [Var (Short «v63»); Con NONE [Var (Short «v61»); Var (Short «v59»)]]]];
                Var (Short «v58»); Con (SOME (Short «None»)) []]);
            (Pcon (SOME (Short «Call_1»))
               [Pcon (SOME (Short «Some»))
                  [Pcon NONE [Pvar «v110»; Pcon NONE [Pvar «v108»; Pcon NONE [Pvar «v106»; Pvar «v104»]]]]; Pvar «v102»;
                Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «v100»; Pcon NONE [Pvar «v98»; Pvar «v97»]]]],
             Con (SOME (Short «Call_1»))
               [Con (SOME (Short «Some»))
                  [Con NONE
                     [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v110»)];
                      Con NONE [Var (Short «v108»); Con NONE [Var (Short «v106»); Var (Short «v104»)]]]];
                Var (Short «v102»);
                Con (SOME (Short «Some»))
                  [Con NONE
                     [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v115»)]; Var (Short «v100»)];
                      Con NONE [Var (Short «v98»); Var (Short «v97»)]]]]); (Pvar «v114»,Var (Short «v116»))]))]
    «stack_rawcall_comp» -/
def stack_rawcall_comp_v : v :=
  Recclosure (merge_env from_stackProg_env_5 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stack_rawcall_comp"), implode (lit "v115"),
        Fun (implode (lit "v116"))
          (Mat (Ident («namespace».Short (implode (lit "v116"))))
            [(Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_rawcall_comp_seq"))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v115")))],
                    Con (some («namespace».Short (implode (lit "Seq"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                                Ident («namespace».Short (implode (lit "v115")))],
                            Ident («namespace».Short (implode (lit "v8")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                                Ident («namespace».Short (implode (lit "v115")))],
                            Ident («namespace».Short (implode (lit "v7")))]]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v33")), Pvar (implode (lit "v31")),
                    Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Con (some («namespace».Short (implode (lit "If"))))
                  [Ident («namespace».Short (implode (lit "v35"))), Ident («namespace».Short (implode (lit "v33"))),
                    Ident («namespace».Short (implode (lit "v31"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v29")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v28")))]]),
              (Pcon (some («namespace».Short (implode (lit "Loop")))) [Pvar (implode (lit "v39"))],
                Con (some («namespace».Short (implode (lit "Loop"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v39")))]]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v65")),
                            Pcon none
                              [Pvar (implode (lit "v63")),
                                Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v59"))]]]],
                    Pvar (implode (lit "v58")), Pcon (some («namespace».Short (implode (lit "None")))) []],
                Con (some («namespace».Short (implode (lit "Call_1"))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                                    Ident («namespace».Short (implode (lit "v115")))],
                                Ident («namespace».Short (implode (lit "v65")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v63"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v61"))),
                                    Ident («namespace».Short (implode (lit "v59")))]]]],
                    Ident («namespace».Short (implode (lit "v58"))),
                    Con (some («namespace».Short (implode (lit "None")))) []]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v110")),
                            Pcon none
                              [Pvar (implode (lit "v108")),
                                Pcon none [Pvar (implode (lit "v106")), Pvar (implode (lit "v104"))]]]],
                    Pvar (implode (lit "v102")),
                    Pcon (some («namespace».Short (implode (lit "Some"))))
                      [Pcon none
                          [Pvar (implode (lit "v100")),
                            Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))]]]],
                Con (some («namespace».Short (implode (lit "Call_1"))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                                    Ident («namespace».Short (implode (lit "v115")))],
                                Ident («namespace».Short (implode (lit "v110")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v108"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v106"))),
                                    Ident («namespace».Short (implode (lit "v104")))]]]],
                    Ident («namespace».Short (implode (lit "v102"))),
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                                    Ident («namespace».Short (implode (lit "v115")))],
                                Ident («namespace».Short (implode (lit "v100")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v98"))),
                                Ident («namespace».Short (implode (lit "v97")))]]]]),
              (Pvar (implode (lit "v114")), Ident («namespace».Short (implode (lit "v116"))))]))]
    (implode (lit "stack_rawcall_comp"))

/- HOL4: from_stackProg_env_6 = write «stack_rawcall_comp» stack_rawcall_comp_v from_stackProg_env_5 -/
def from_stackProg_env_6 : sem_env v :=
  write (implode (lit "stack_rawcall_comp")) stack_rawcall_comp_v from_stackProg_env_5

/- HOL4: stack_rawcall_comp_top_v =
  Closure (merge_env from_stackProg_env_6 (merge_env from_labProg_env_280 init_env)) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Seq»)) [Pvar «v8»; Pvar «v7»],
            Con (SOME (Short «Seq»))
              [App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v13»)]; Var (Short «v8»)];
               App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v13»)]; Var (Short «v7»)]]);
           (Pvar «v12»,App Opapp [App Opapp [Var (Short «stack_rawcall_comp»); Var (Short «v13»)]; Var (Short «v14»)])])) -/
def stack_rawcall_comp_top_v : v :=
  Closure (merge_env from_stackProg_env_6 (merge_env from_labProg_env_280 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Seq")))) [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Con (some («namespace».Short (implode (lit "Seq"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                        Ident («namespace».Short (implode (lit "v13")))],
                    Ident («namespace».Short (implode (lit "v8")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                        Ident («namespace».Short (implode (lit "v13")))],
                    Ident («namespace».Short (implode (lit "v7")))]]),
          (Pvar (implode (lit "v12")),
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "stack_rawcall_comp"))),
                    Ident («namespace».Short (implode (lit "v13")))],
                Ident («namespace».Short (implode (lit "v14")))])]))

/- HOL4: from_stackProg_env_7 = write «stack_rawcall_comp_top» stack_rawcall_comp_top_v from_stackProg_env_6 -/
def from_stackProg_env_7 : sem_env v :=
  write (implode (lit "stack_rawcall_comp_top")) stack_rawcall_comp_top_v from_stackProg_env_6

/- HOL4: stack_rawcall_compile_v =
  Closure (merge_env from_stackProg_env_7 (merge_env from_labProg_env_280 init_env)) «v7»
    (Let (SOME «v6»)
       (App Opapp [App Opapp [Var (Short «stack_rawcall_collect_info»); Var (Short «v7»)]; Con (SOME (Short «Ln»)) []])
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»));
              Fun «v5»
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE
                           [Var (Short «v4»);
                            Con NONE
                              [App Opapp
                                 [App Opapp [Var (Short «stack_rawcall_comp_top»); Var (Short «v6»)]; Var (Short «v2»)];
                               Var (Short «v1»)]])])])]; Var (Short «v7»)])) -/
def stack_rawcall_compile_v : v :=
  Closure (merge_env from_stackProg_env_7 (merge_env from_labProg_env_280 init_env)) (implode (lit "v7"))
    (Let (some (implode (lit "v6")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "stack_rawcall_collect_info"))),
              Ident («namespace».Short (implode (lit "v7")))],
          Con (some («namespace».Short (implode (lit "Ln")))) []])
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              Fun (implode (lit "v5"))
                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "stack_rawcall_comp_top"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))]])])])],
          Ident («namespace».Short (implode (lit "v7")))]))

/- HOL4: from_stackProg_env_8 = write «stack_rawcall_compile» stack_rawcall_compile_v from_stackProg_env_7 -/
def from_stackProg_env_8 : sem_env v :=
  write (implode (lit "stack_rawcall_compile")) stack_rawcall_compile_v from_stackProg_env_7

/- HOL4: stacklang_list_seq_v =
  Recclosure (merge_env from_stackProg_env_8 (merge_env from_labProg_env_280 init_env))
    [(«stacklang_list_seq»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Skip_1»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «Seq»))
                [Var (Short «v4»);
                 App Opapp
                   [Var (Short «stacklang_list_seq»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])]
    «stacklang_list_seq» -/
def stacklang_list_seq_v : v :=
  Recclosure (merge_env from_stackProg_env_8 (merge_env from_labProg_env_280 init_env))
    [(implode (lit "stacklang_list_seq"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Skip_1")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v4")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Seq"))))
                      [Ident («namespace».Short (implode (lit "v4"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]]])])])]
    (implode (lit "stacklang_list_seq"))

/- HOL4: from_stackProg_env_9 = write «stacklang_list_seq» stacklang_list_seq_v from_stackProg_env_8 -/
def from_stackProg_env_9 : sem_env v :=
  write (implode (lit "stacklang_list_seq")) stacklang_list_seq_v from_stackProg_env_8

/- HOL4: data_to_word_get_gen_size_v =
  Closure (merge_env from_stackProg_env_9 (merge_env from_labProg_env_280 init_env)) «v3»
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
def data_to_word_get_gen_size_v : v :=
  Closure (merge_env from_stackProg_env_9 (merge_env from_labProg_env_280 init_env)) (implode (lit "v3"))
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
            ast.If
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

/- HOL4: from_stackProg_env_10 = write «data_to_word_get_gen_size» data_to_word_get_gen_size_v from_stackProg_env_9 -/
def from_stackProg_env_10 : sem_env v :=
  write (implode (lit "data_to_word_get_gen_size")) data_to_word_get_gen_size_v from_stackProg_env_9

/- HOL4: stack_alloc_setnewtrigger_v =
  Closure (merge_env from_stackProg_env_10 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v4»
          (Fun «v3»
             (App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Const_1»))
                         [Lit (IntLit 1);
                          App Opapp
                            [App Opapp [Var (Short «data_to_word_get_gen_size»); Var (Short «v1»)]; Var (Short «v3»)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Get»)) [Lit (IntLit 7); Con (SOME (Short «Allocsize»)) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Or»)) []; Lit (IntLit 4); Var (Short «v2»);
                                   Con (SOME (Short «Reg_1»)) [Var (Short «v2»)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Sub»)) []; Lit (IntLit 4); Lit (IntLit 4);
                                      Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «If»))
                                  [Con (SOME (Short «Lower»)) []; Lit (IntLit 1);
                                   Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)];
                                   Con (SOME (Short «If»))
                                     [Con (SOME (Short «Lower»)) []; Lit (IntLit 4);
                                      Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)];
                                      Con (SOME (Short «Set»)) [Con (SOME (Short «Triggergc»)) []; Var (Short «v2»)];
                                      Con (SOME (Short «If»))
                                        [Con (SOME (Short «Test»)) []; Lit (IntLit 7);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                     Var (Short «v1»)]; Lit (IntLit 1)])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))];
                                         Con (SOME (Short «Seq»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Binop»))
                                                    [Con (SOME (Short «Add»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                                     Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]]]];
                                            Con (SOME (Short «Set»)) [Con (SOME (Short «Triggergc»)) []; Lit (IntLit 7)]];
                                         Con (SOME (Short «Set»)) [Con (SOME (Short «Triggergc»)) []; Var (Short «v2»)]]];
                                   Con (SOME (Short «If»))
                                     [Con (SOME (Short «Lower»)) []; Lit (IntLit 4);
                                      Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                      Con (SOME (Short «Set»)) [Con (SOME (Short «Triggergc»)) []; Var (Short «v2»)];
                                      Con (SOME (Short «Seq»))
                                        [Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Add»)) []; Lit (IntLit 1); Lit (IntLit 1);
                                                  Con (SOME (Short «Reg_1»)) [Var (Short «v4»)]]]];
                                         Con (SOME (Short «Set»)) [Con (SOME (Short «Triggergc»)) []; Lit (IntLit 1)]]]];
                                Con (SOME (Short «[]»)) []]]]]]])))) -/
def stack_alloc_setnewtrigger_v : v :=
  Closure (merge_env from_stackProg_env_10 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (App Opapp
            [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Const_1"))))
                        [Lit (IntLit (int_of_num 1)),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_get_gen_size"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v3")))]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Get"))))
                        [Lit (IntLit (int_of_num 7)), Con (some («namespace».Short (implode (lit "Allocsize")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v2"))),
                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                        [Ident («namespace».Short (implode (lit "v2")))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                          Lit (IntLit (int_of_num 4)), Lit (IntLit (int_of_num 4)),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Ident («namespace».Short (implode (lit "v4")))]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "If"))))
                                    [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                      Lit (IntLit (int_of_num 1)),
                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                        [Lit (IntLit (int_of_num 7))],
                                      Con (some («namespace».Short (implode (lit "If"))))
                                        [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                          Lit (IntLit (int_of_num 4)),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Lit (IntLit (int_of_num 7))],
                                          Con (some («namespace».Short (implode (lit "Set"))))
                                            [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Con (some («namespace».Short (implode (lit "If"))))
                                            [Con (some («namespace».Short (implode (lit "Test")))) [],
                                              Lit (IntLit (int_of_num 7)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                            Ident («namespace».Short (implode (lit "v1")))],
                                                        Lit (IntLit (int_of_num 1))])
                                                    (ast.If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                              Con (some («namespace».Short (implode (lit "Seq"))))
                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                              Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                [Ident («namespace».Short (implode (lit "v4")))]]]],
                                                  Con (some («namespace».Short (implode (lit "Set"))))
                                                    [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                                      Lit (IntLit (int_of_num 7))]],
                                              Con (some («namespace».Short (implode (lit "Set"))))
                                                [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
                                      Con (some («namespace».Short (implode (lit "If"))))
                                        [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                          Lit (IntLit (int_of_num 4)),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Lit (IntLit (int_of_num 1))],
                                          Con (some («namespace».Short (implode (lit "Set"))))
                                            [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Con (some («namespace».Short (implode (lit "Seq"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                          Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1)),
                                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                            [Ident («namespace».Short (implode (lit "v4")))]]]],
                                              Con (some («namespace».Short (implode (lit "Set"))))
                                                [Con (some («namespace».Short (implode (lit "Triggergc")))) [],
                                                  Lit (IntLit (int_of_num 1))]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]))))

/- HOL4: from_stackProg_env_11 = write «stack_alloc_setnewtrigger» stack_alloc_setnewtrigger_v from_stackProg_env_10 -/
def from_stackProg_env_11 : sem_env v :=
  write (implode (lit "stack_alloc_setnewtrigger")) stack_alloc_setnewtrigger_v from_stackProg_env_10

/- HOL4: stack_alloc_clear_top_inst_v =
  Closure (merge_env from_stackProg_env_11 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «Seq»))
             [Con (SOME (Short «Inst_1»))
                [Con (SOME (Short «Arith»))
                   [Con (SOME (Short «Shift_1»))
                      [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v2»); Var (Short «v2»);
                       Con (SOME (Short «Imm_1»))
                         [Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v1»)];
                                      Var (Short «v3»)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»))); Lit (IntLit 1)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]]];
              Con (SOME (Short «Inst_1»))
                [Con (SOME (Short «Arith»))
                   [Con (SOME (Short «Shift_1»))
                      [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v2»); Var (Short «v2»);
                       Con (SOME (Short «Imm_1»))
                         [Let (SOME «k»)
                            (App (Arith Sub IntT)
                               [Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v1»)];
                                      Var (Short «v3»)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»))); Lit (IntLit 1)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]]]]))) -/
def stack_alloc_clear_top_inst_v : v :=
  Closure (merge_env from_stackProg_env_11 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "Seq"))))
          [Con (some («namespace».Short (implode (lit "Inst_1"))))
              [Con (some («namespace».Short (implode (lit "Arith"))))
                  [Con (some («namespace».Short (implode (lit "Shift_1"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                        Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                          [Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v3")))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                  Lit (IntLit (int_of_num 1))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]]],
            Con (some («namespace».Short (implode (lit "Inst_1"))))
              [Con (some («namespace».Short (implode (lit "Arith"))))
                  [Con (some («namespace».Short (implode (lit "Shift_1"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
                        Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                          [Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v3")))])
                                    (ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                  Lit (IntLit (int_of_num 1))])
                              (ast.If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]]]])))

/- HOL4: from_stackProg_env_12 = write «stack_alloc_clear_top_inst» stack_alloc_clear_top_inst_v from_stackProg_env_11 -/
def from_stackProg_env_12 : sem_env v :=
  write (implode (lit "stack_alloc_clear_top_inst")) stack_alloc_clear_top_inst_v from_stackProg_env_11

/- HOL4: stack_alloc_memcpy_code_v =
  Closure (merge_env from_stackProg_env_12 (merge_env from_labProg_env_280 init_env)) «v1»
    (Con (SOME (Short «Loop»))
       [Con (SOME (Short «If»))
          [Con (SOME (Short «Notequal»)) []; Lit (IntLit 0); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
           App Opapp
             [Var (Short «stacklang_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Inst_1»))
                   [Con (SOME (Short «Mem»))
                      [Con (SOME (Short «Load»)) []; Lit (IntLit 1);
                       Con (SOME (Short «Addr»)) [Lit (IntLit 2); Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Add»)) []; Lit (IntLit 2); Lit (IntLit 2);
                             Con (SOME (Short «Imm_1»))
                               [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Sub»)) []; Lit (IntLit 0); Lit (IntLit 0);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Store»)) []; Lit (IntLit 1);
                                Con (SOME (Short «Addr»)) [Lit (IntLit 3); Lit (IntLit 0)]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Add»)) []; Lit (IntLit 3); Lit (IntLit 3);
                                      Con (SOME (Short «Imm_1»))
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                             Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]]) -/
def stack_alloc_memcpy_code_v : v :=
  Closure (merge_env from_stackProg_env_12 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "Loop"))))
      [Con (some («namespace».Short (implode (lit "If"))))
          [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 0)),
            Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
            App Opapp
              [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Mem"))))
                          [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 1)),
                            Con (some («namespace».Short (implode (lit "Addr"))))
                              [Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Arith"))))
                              [Con (some («namespace».Short (implode (lit "Binop"))))
                                  [Con (some («namespace».Short (implode (lit "Add")))) [], Lit (IntLit (int_of_num 2)),
                                    Lit (IntLit (int_of_num 2)),
                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_bytes")))),
                                            Ident («namespace».Short (implode (lit "v1")))]]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Binop"))))
                                      [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                        Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 1))]]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store")))) [],
                                        Lit (IntLit (int_of_num 1)),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                      [Con (some («namespace».Short (implode (lit "Arith"))))
                                          [Con (some («namespace».Short (implode (lit "Binop"))))
                                              [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 3)),
                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
            Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]])

/- HOL4: from_stackProg_env_13 = write «stack_alloc_memcpy_code» stack_alloc_memcpy_code_v from_stackProg_env_12 -/
def from_stackProg_env_13 : sem_env v :=
  write (implode (lit "stack_alloc_memcpy_code")) stack_alloc_memcpy_code_v from_stackProg_env_12

/- HOL4: data_to_word_shift_length_v =
  Closure (merge_env from_stackProg_env_13 (merge_env from_labProg_env_280 init_env)) «v1»
    (App (Arith Add IntT)
       [App (Arith Add IntT)
          [App (Arith Add IntT)
             [App (Arith Add IntT)
                [Lit (IntLit 1);
                 App Opapp
                   [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefpad_bits»)); Var (Short «v1»)]];
              App Opapp
                [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»)); Var (Short «v1»)]];
           App Opapp [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»)); Var (Short «v1»)]];
        Lit (IntLit 1)]) -/
def data_to_word_shift_length_v : v :=
  Closure (merge_env from_stackProg_env_13 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (App (Arith ast.Add IntT)
      [App (Arith ast.Add IntT)
          [App (Arith ast.Add IntT)
              [App (Arith ast.Add IntT)
                  [Lit (IntLit (int_of_num 1)),
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefpad_bits")))),
                        Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                    Ident («namespace».Short (implode (lit "v1")))]],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                Ident («namespace».Short (implode (lit "v1")))]],
        Lit (IntLit (int_of_num 1))])

/- HOL4: from_stackProg_env_14 = write «data_to_word_shift_length» data_to_word_shift_length_v from_stackProg_env_13 -/
def from_stackProg_env_14 : sem_env v :=
  write (implode (lit "data_to_word_shift_length")) data_to_word_shift_length_v from_stackProg_env_13

/- HOL4: data_to_word_small_shift_length_v =
  Closure (merge_env from_stackProg_env_14 (merge_env from_labProg_env_280 init_env)) «v1»
    (App (Arith Add IntT)
       [App (Arith Add IntT)
          [App Opapp [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»)); Var (Short «v1»)];
           App Opapp [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeftag_bits»)); Var (Short «v1»)]];
        Lit (IntLit 1)]) -/
def data_to_word_small_shift_length_v : v :=
  Closure (merge_env from_stackProg_env_14 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (App (Arith ast.Add IntT)
      [App (Arith ast.Add IntT)
          [App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                Ident («namespace».Short (implode (lit "v1")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                Ident («namespace».Short (implode (lit "v1")))]],
        Lit (IntLit (int_of_num 1))])

/- HOL4: from_stackProg_env_15 =
  write «data_to_word_small_shift_length» data_to_word_small_shift_length_v from_stackProg_env_14 -/
def from_stackProg_env_15 : sem_env v :=
  write (implode (lit "data_to_word_small_shift_length")) data_to_word_small_shift_length_v from_stackProg_env_14

/- HOL4: stack_alloc_word_gc_move_code_v =
  Closure (merge_env from_stackProg_env_15 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «If»))
          [Con (SOME (Short «Test»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
           Con (SOME (Short «Skip_1»)) [];
           App Opapp
             [Var (Short «stacklang_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Inst_1»))
                   [Con (SOME (Short «Arith»))
                      [Con (SOME (Short «Binop»))
                         [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 5);
                          Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Get»)) [Lit (IntLit 1); Con (SOME (Short «Currheap»)) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Shift_1»))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                Con (SOME (Short «Imm_1»))
                                  [App Opapp [Var (Short «data_to_word_shift_length»); Var (Short «v2»)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Shift_1»))
                                  [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Add»)) []; Lit (IntLit 0); Lit (IntLit 0);
                                      Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Mem»))
                                     [Con (SOME (Short «Load»)) []; Lit (IntLit 1);
                                      Con (SOME (Short «Addr»)) [Lit (IntLit 0); Lit (IntLit 0)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «If»))
                                     [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                      Con (SOME (Short «Imm_1»)) [Lit (IntLit 3)];
                                      App Opapp
                                        [Var (Short «stacklang_list_seq»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Shift_1»))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 1);
                                                     Lit (IntLit 1); Con (SOME (Short «Imm_1»)) [Lit (IntLit 2)]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Inst_1»))
                                                 [Con (SOME (Short «Arith»))
                                                    [Con (SOME (Short «Shift_1»))
                                                       [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 1);
                                                        Lit (IntLit 1);
                                                        Con (SOME (Short «Imm_1»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_shift_length»); Var (Short «v2»)]]]]];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «stack_alloc_clear_top_inst»); Var (Short «v1»)];
                                                        Lit (IntLit 5)];
                                                     Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App Opapp
                                                             [Var (Short «data_to_word_small_shift_length»);
                                                              Var (Short «v2»)]; Lit (IntLit 1)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Or»)) []; Lit (IntLit 5);
                                                              Lit (IntLit 5);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                     Con (SOME (Short «[]»)) []]]]]];
                                      App Opapp
                                        [Var (Short «stacklang_list_seq»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Shift_1»))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 1);
                                                     Lit (IntLit 1);
                                                     Con (SOME (Short «Imm_1»))
                                                       [Let (SOME «k»)
                                                          (App (Arith Sub IntT)
                                                             [App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                 Var (Short «v1»)];
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldeflen_size»));
                                                                 Var (Short «v2»)]])
                                                          (If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                             (Var (Short «k»)))]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Inst_1»))
                                                 [Con (SOME (Short «Arith»))
                                                    [Con (SOME (Short «Binop»))
                                                       [Con (SOME (Short «Add»)) []; Lit (IntLit 1); Lit (IntLit 1);
                                                        Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Inst_1»))
                                                    [Con (SOME (Short «Arith»))
                                                       [Con (SOME (Short «Binop»))
                                                          [Con (SOME (Short «Or»)) []; Lit (IntLit 6); Lit (IntLit 1);
                                                           Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Or»)) []; Lit (IntLit 2);
                                                              Lit (IntLit 0);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Inst_1»))
                                                          [Con (SOME (Short «Arith»))
                                                             [Con (SOME (Short «Binop»))
                                                                [Con (SOME (Short «Or»)) []; Lit (IntLit 0);
                                                                 Lit (IntLit 1);
                                                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «stack_alloc_memcpy_code»); Var (Short «v1»)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Short «Inst_1»))
                                                                [Con (SOME (Short «Arith»))
                                                                   [Con (SOME (Short «Binop»))
                                                                      [Con (SOME (Short «Or»)) []; Lit (IntLit 0);
                                                                       Lit (IntLit 6);
                                                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 6)]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Short «Inst_1»))
                                                                   [Con (SOME (Short «Arith»))
                                                                      [Con (SOME (Short «Shift_1»))
                                                                         [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                                          Lit (IntLit 0); Lit (IntLit 0);
                                                                          Con (SOME (Short «Imm_1»))
                                                                            [App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short «asm_arch_shift»));
                                                                                Var (Short «v1»)]]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «Inst_1»))
                                                                      [Con (SOME (Short «Arith»))
                                                                         [Con (SOME (Short «Binop»))
                                                                            [Con (SOME (Short «Sub»)) [];
                                                                             Lit (IntLit 2); Lit (IntLit 2);
                                                                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)]]]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Inst_1»))
                                                                         [Con (SOME (Short «Arith»))
                                                                            [Con (SOME (Short «Binop»))
                                                                               [Con (SOME (Short «Or»)) [];
                                                                                Lit (IntLit 0); Lit (IntLit 4);
                                                                                Con (SOME (Short «Reg_1»))
                                                                                  [Lit (IntLit 4)]]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Shift_1»))
                                                                                  [Con (SOME (Long «Ast» (Short «Lsl»)))
                                                                                     []; Lit (IntLit 0); Lit (IntLit 0);
                                                                                   Con (SOME (Short «Imm_1»))
                                                                                     [Lit (IntLit 2)]]]];
                                                                          Con (SOME (Short «::»))
                                                                            [Con (SOME (Short «Inst_1»))
                                                                               [Con (SOME (Short «Mem»))
                                                                                  [Con (SOME (Short «Store»)) [];
                                                                                   Lit (IntLit 0);
                                                                                   Con (SOME (Short «Addr»))
                                                                                     [Lit (IntLit 2); Lit (IntLit 0)]]];
                                                                             Con (SOME (Short «::»))
                                                                               [Con (SOME (Short «Inst_1»))
                                                                                  [Con (SOME (Short «Arith»))
                                                                                     [Con (SOME (Short «Binop»))
                                                                                        [Con (SOME (Short «Or»)) [];
                                                                                         Lit (IntLit 1); Lit (IntLit 4);
                                                                                         Con (SOME (Short «Reg_1»))
                                                                                           [Lit (IntLit 4)]]]];
                                                                                Con (SOME (Short «::»))
                                                                                  [App Opapp
                                                                                     [App Opapp
                                                                                        [App Opapp
                                                                                           [Var
                                                                                              (Short
                                                                                                 «stack_alloc_clear_top_inst»);
                                                                                            Var (Short «v1»)];
                                                                                         Lit (IntLit 5)];
                                                                                      Let (SOME «k»)
                                                                                        (App (Arith Sub IntT)
                                                                                           [App Opapp
                                                                                              [Var
                                                                                                 (Short
                                                                                                    «data_to_word_small_shift_length»);
                                                                                               Var (Short «v2»)];
                                                                                            Lit (IntLit 1)])
                                                                                        (If
                                                                                           (App (Test (Compare Lt) IntT)
                                                                                              [Var (Short «k»);
                                                                                               Lit (IntLit 0)])
                                                                                           (Lit (IntLit 0))
                                                                                           (Var (Short «k»)))];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con (SOME (Short «Inst_1»))
                                                                                        [Con (SOME (Short «Arith»))
                                                                                           [Con (SOME (Short «Shift_1»))
                                                                                              [Con
                                                                                                 (SOME
                                                                                                    (Long «Ast»
                                                                                                       (Short «Lsl»)))
                                                                                                 []; Lit (IntLit 1);
                                                                                               Lit (IntLit 1);
                                                                                               Con
                                                                                                 (SOME (Short «Imm_1»))
                                                                                                 [App Opapp
                                                                                                    [Var
                                                                                                       (Short
                                                                                                          «data_to_word_shift_length»);
                                                                                                     Var (Short «v2»)]]]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con (SOME (Short «Inst_1»))
                                                                                           [Con (SOME (Short «Arith»))
                                                                                              [Con
                                                                                                 (SOME (Short «Binop»))
                                                                                                 [Con
                                                                                                    (SOME (Short «Or»))
                                                                                                    []; Lit (IntLit 5);
                                                                                                  Lit (IntLit 5);
                                                                                                  Con
                                                                                                    (SOME
                                                                                                       (Short «Reg_1»))
                                                                                                    [Lit (IntLit 1)]]]];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con (SOME (Short «Inst_1»))
                                                                                              [Con
                                                                                                 (SOME (Short «Arith»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Binop»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Add»))
                                                                                                       [];
                                                                                                     Lit (IntLit 4);
                                                                                                     Lit (IntLit 4);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «Reg_1»))
                                                                                                       [Lit (IntLit 6)]]]];
                                                                                            Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]];
                                   Con (SOME (Short «[]»)) []]]]]]]]]])) -/
def stack_alloc_word_gc_move_code_v : v :=
  Closure (merge_env from_stackProg_env_15 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "If"))))
        [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 5)),
          Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
          Con (some («namespace».Short (implode (lit "Skip_1")))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Arith"))))
                        [Con (some («namespace».Short (implode (lit "Binop"))))
                            [Con (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 0)),
                              Lit (IntLit (int_of_num 5)),
                              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 5))]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Get"))))
                        [Lit (IntLit (int_of_num 1)), Con (some («namespace».Short (implode (lit "Currheap")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_shift_length"))),
                                              Ident («namespace».Short (implode (lit "v2")))]]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsl")))))
                                            [],
                                          Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_shift")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                [Lit (IntLit (int_of_num 1))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Mem"))))
                                            [Con (some («namespace».Short (implode (lit "Load")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "If"))))
                                            [Con (some («namespace».Short (implode (lit "Test")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 3))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lsr")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                    [Lit (IntLit (int_of_num 2))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                [Con
                                                                    (some («namespace».Short (implode (lit "Shift_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Lsl")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Imm_1"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_shift_length"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))]]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "stack_alloc_clear_top_inst"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (IntLit (int_of_num 5))],
                                                                  Let (some (implode (lit "k")))
                                                                    (App (Arith ast.Sub IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_small_shift_length"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (IntLit (int_of_num 1))])
                                                                    (ast.If
                                                                      (App (Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                                          Lit (IntLit (int_of_num 0))])
                                                                      (Lit (IntLit (int_of_num 0)))
                                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Arith"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Or"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 5)),
                                                                              Lit (IntLit (int_of_num 5)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Reg_1"))))
                                                                                [Lit (IntLit (int_of_num 1))]]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lsr")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                    [Let (some (implode (lit "k")))
                                                                        (App (Arith ast.Sub IntT)
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "asm_arch_width_bits")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_labProg"))
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v2")))]])
                                                                        (ast.If
                                                                          (App (Test (Compare Lt) IntT)
                                                                            [Ident
                                                                                («namespace».Short (implode (lit "k"))),
                                                                              Lit (IntLit (int_of_num 0))])
                                                                          (Lit (IntLit (int_of_num 0)))
                                                                          (Ident
                                                                            («namespace».Short
                                                                              (implode (lit "k")))))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Add"))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Imm_1"))))
                                                                        [Lit (IntLit (int_of_num 1))]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Binop"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Or"))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 6)),
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Reg_1"))))
                                                                            [Lit (IntLit (int_of_num 1))]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Arith"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Or"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 2)),
                                                                              Lit (IntLit (int_of_num 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Reg_1"))))
                                                                                [Lit (IntLit (int_of_num 0))]]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Inst_1"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Arith"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Binop"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Or"))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 0)),
                                                                                  Lit (IntLit (int_of_num 1)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Reg_1"))))
                                                                                    [Lit (IntLit (int_of_num 1))]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "stack_alloc_memcpy_code"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inst_1"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Arith"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Binop"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Or"))))
                                                                                            [],
                                                                                          Lit (IntLit (int_of_num 0)),
                                                                                          Lit (IntLit (int_of_num 6)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Reg_1"))))
                                                                                            [Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 6))]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Inst_1"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Arith"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Shift_1"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Lsl")))))
                                                                                                [],
                                                                                              Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Lit
                                                                                                (IntLit (int_of_num 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Imm_1"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "from_labProg"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "asm_arch_shift")))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v1")))]]]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inst_1"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Arith"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Binop"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "Sub"))))
                                                                                                    [],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 2)),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 2)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Reg_1"))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0))]]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Inst_1"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Arith"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Binop"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Or"))))
                                                                                                        [],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0)),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            4)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Reg_1"))))
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                4))]]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Inst_1"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Arith"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Shift_1"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Ast"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Lsl")))))
                                                                                                            [],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Imm_1"))))
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    2))]]]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Inst_1"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Mem"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Store"))))
                                                                                                            [],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Addr"))))
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    2)),
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    0))]]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Inst_1"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Arith"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Binop"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Or"))))
                                                                                                                    [],
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        1)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        4)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Reg_1"))))
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            4))]]]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "stack_alloc_clear_top_inst"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v1")))],
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        5))],
                                                                                                              Let
                                                                                                                (some
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "k")))
                                                                                                                (App
                                                                                                                  (Arith
                                                                                                                    ast.Sub
                                                                                                                    IntT)
                                                                                                                  [App
                                                                                                                      Opapp
                                                                                                                      [Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "data_to_word_small_shift_length"))),
                                                                                                                        Ident
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "v2")))],
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                        (int_of_num
                                                                                                                          1))])
                                                                                                                (ast.If
                                                                                                                  (App
                                                                                                                    (Test
                                                                                                                      (Compare
                                                                                                                        Lt)
                                                                                                                      IntT)
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "k"))),
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0))])
                                                                                                                  (Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0)))
                                                                                                                  (Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "k")))))],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Inst_1"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Arith"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Shift_1"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Ast"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Lsl")))))
                                                                                                                            [],
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                1)),
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                1)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Imm_1"))))
                                                                                                                            [App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "data_to_word_shift_length"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v2")))]]]]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Inst_1"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Arith"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Binop"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Or"))))
                                                                                                                                [],
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    5)),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    5)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Reg_1"))))
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        1))]]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Inst_1"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Arith"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Binop"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Add"))))
                                                                                                                                    [],
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        4)),
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        4)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Reg_1"))))
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            6))]]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "[]"))))
                                                                                                                        []]]]]]]]]]]]]]]]]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]))

/- HOL4: from_stackProg_env_16 =
  write «stack_alloc_word_gc_move_code» stack_alloc_word_gc_move_code_v from_stackProg_env_15 -/
def from_stackProg_env_16 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_code")) stack_alloc_word_gc_move_code_v from_stackProg_env_15

/- HOL4: stack_alloc_word_gc_move_bitmap_code_v =
  Closure (merge_env from_stackProg_env_16 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notlower»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 2)];
              Con (SOME (Short «If»))
                [Con (SOME (Short «Test»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Shift_1»))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Stackloadany»)) [Lit (IntLit 5); Lit (IntLit 8)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Shift_1»))
                                  [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_word_gc_move_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Stackstoreany»)) [Lit (IntLit 5); Lit (IntLit 8)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                            Con (SOME (Short «Imm_1»))
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                   Con (SOME (Short «[]»)) []]]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gc_move_bitmap_code_v : v :=
  Closure (merge_env from_stackProg_env_16 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notlower")))) [], Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 2))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 7)),
                  Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Stackloadany"))))
                            [Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 8))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsr")))))
                                            [],
                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [Lit (IntLit (int_of_num 1))]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_alloc_word_gc_move_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Stackstoreany"))))
                                        [Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              Ident («namespace».Short (implode (lit "v1")))]]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_17 =
  write «stack_alloc_word_gc_move_bitmap_code» stack_alloc_word_gc_move_bitmap_code_v from_stackProg_env_16 -/
def from_stackProg_env_17 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_bitmap_code")) stack_alloc_word_gc_move_bitmap_code_v
    from_stackProg_env_16

/- HOL4: stack_alloc_word_gc_move_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_17 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Nottest»)) []; Lit (IntLit 0); Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Bitmapload»)) [Lit (IntLit 7); Lit (IntLit 9)];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp [Var (Short «stack_alloc_word_gc_move_bitmap_code»); Var (Short «v1»)];
                          Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Bitmapload»)) [Lit (IntLit 0); Lit (IntLit 9)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Add»)) []; Lit (IntLit 9); Lit (IntLit 9);
                                      Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)]; Lit (IntLit 1)])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]]; Con (SOME (Short «[]»)) []]]]]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gc_move_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_17 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 0)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 0))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Bitmapload"))))
                        [Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 9))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_alloc_word_gc_move_bitmap_code"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Bitmapload"))))
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 9))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 9)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 1))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (IntLit (int_of_num 1))])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_18 =
  write «stack_alloc_word_gc_move_bitmaps_code» stack_alloc_word_gc_move_bitmaps_code_v from_stackProg_env_17 -/
def from_stackProg_env_18 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_bitmaps_code")) stack_alloc_word_gc_move_bitmaps_code_v
    from_stackProg_env_17

/- HOL4: stack_alloc_word_gc_move_roots_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_18 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Nottest»)) []; Lit (IntLit 9); Con (SOME (Short «Reg_1»)) [Lit (IntLit 9)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 9);
                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 9)]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Sub»)) []; Lit (IntLit 9); Lit (IntLit 9);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_word_gc_move_bitmaps_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Stackloadany»)) [Lit (IntLit 9); Lit (IntLit 8)];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gc_move_roots_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_18 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 9)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 9))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Arith"))))
                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                [Con (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 0)),
                                  Lit (IntLit (int_of_num 9)),
                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                    [Lit (IntLit (int_of_num 9))]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                      Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 9)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short (implode (lit "stack_alloc_word_gc_move_bitmaps_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Stackloadany"))))
                                        [Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_19 =
  write «stack_alloc_word_gc_move_roots_bitmaps_code» stack_alloc_word_gc_move_roots_bitmaps_code_v
    from_stackProg_env_18 -/
def from_stackProg_env_19 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_roots_bitmaps_code")) stack_alloc_word_gc_move_roots_bitmaps_code_v
    from_stackProg_env_18

/- HOL4: stack_alloc_word_gc_move_list_code_v =
  Closure (merge_env from_stackProg_env_19 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Load»)) []; Lit (IntLit 5);
                          Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Sub»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp [Var (Short «stack_alloc_word_gc_move_code»); Var (Short «v1»)];
                             Var (Short «v2»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store»)) []; Lit (IntLit 5);
                                   Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Binop»))
                                        [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                         Con (SOME (Short «Imm_1»))
                                           [App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gc_move_list_code_v : v :=
  Closure (merge_env from_stackProg_env_19 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 5)),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_alloc_word_gc_move_code"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Lit (IntLit (int_of_num 5)),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                  Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                          Ident («namespace».Short (implode (lit "v1")))]]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_20 =
  write «stack_alloc_word_gc_move_list_code» stack_alloc_word_gc_move_list_code_v from_stackProg_env_19 -/
def from_stackProg_env_20 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_list_code")) stack_alloc_word_gc_move_list_code_v from_stackProg_env_19

/- HOL4: stack_alloc_word_gc_move_loop_code_v =
  Closure (merge_env from_stackProg_env_20 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 3); Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Load»)) []; Lit (IntLit 7);
                          Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «If»))
                         [Con (SOME (Short «Test»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 4)];
                          App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v2»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                            Con (SOME (Short «Imm_1»))
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «stack_alloc_word_gc_move_list_code»); Var (Short «v1»)];
                                         Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                          App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v2»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                               Con (SOME (Short «Imm_1»))
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                     Var (Short «v1»)]]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                                  Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)]]]];
                                         Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «[]»)) []]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gc_move_loop_code_v : v :=
  Closure (merge_env from_stackProg_env_20 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 8))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "If"))))
                            [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 4))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                Ident («namespace».Short (implode (lit "v2")))]])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              Ident («namespace».Short (implode (lit "v1")))]]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "stack_alloc_word_gc_move_list_code"))),
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                Ident («namespace».Short (implode (lit "v2")))]])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [Lit (IntLit (int_of_num 1))]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsl")))))
                                                            [],
                                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "asm_arch_shift")))),
                                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                              Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                [Lit (IntLit (int_of_num 7))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_21 =
  write «stack_alloc_word_gc_move_loop_code» stack_alloc_word_gc_move_loop_code_v from_stackProg_env_20 -/
def from_stackProg_env_21 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_move_loop_code")) stack_alloc_word_gc_move_loop_code_v from_stackProg_env_20

/- HOL4: stack_alloc_word_gen_gc_move_code_v =
  Closure (merge_env from_stackProg_env_21 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «If»))
          [Con (SOME (Short «Test»)) []; Lit (IntLit 5); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
           Con (SOME (Short «Skip_1»)) [];
           App Opapp
             [Var (Short «stacklang_list_seq»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Inst_1»))
                   [Con (SOME (Short «Arith»))
                      [Con (SOME (Short «Binop»))
                         [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 5);
                          Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Get»)) [Lit (IntLit 1); Con (SOME (Short «Currheap»)) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Shift_1»))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                Con (SOME (Short «Imm_1»))
                                  [App Opapp [Var (Short «data_to_word_shift_length»); Var (Short «v2»)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Shift_1»))
                                  [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_shift»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Add»)) []; Lit (IntLit 0); Lit (IntLit 0);
                                      Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Mem»))
                                     [Con (SOME (Short «Load»)) []; Lit (IntLit 1);
                                      Con (SOME (Short «Addr»)) [Lit (IntLit 0); Lit (IntLit 0)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «If»))
                                     [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                      Con (SOME (Short «Imm_1»)) [Lit (IntLit 3)];
                                      App Opapp
                                        [Var (Short «stacklang_list_seq»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Shift_1»))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 1);
                                                     Lit (IntLit 1); Con (SOME (Short «Imm_1»)) [Lit (IntLit 2)]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Inst_1»))
                                                 [Con (SOME (Short «Arith»))
                                                    [Con (SOME (Short «Shift_1»))
                                                       [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 1);
                                                        Lit (IntLit 1);
                                                        Con (SOME (Short «Imm_1»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_shift_length»); Var (Short «v2»)]]]]];
                                               Con (SOME (Short «::»))
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «stack_alloc_clear_top_inst»); Var (Short «v1»)];
                                                        Lit (IntLit 5)];
                                                     Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App Opapp
                                                             [Var (Short «data_to_word_small_shift_length»);
                                                              Var (Short «v2»)]; Lit (IntLit 1)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Or»)) []; Lit (IntLit 5);
                                                              Lit (IntLit 5);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                     Con (SOME (Short «[]»)) []]]]]];
                                      App Opapp
                                        [Var (Short «stacklang_list_seq»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Inst_1»))
                                              [Con (SOME (Short «Arith»))
                                                 [Con (SOME (Short «Binop»))
                                                    [Con (SOME (Short «Or»)) []; Lit (IntLit 6); Lit (IntLit 1);
                                                     Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Inst_1»))
                                                 [Con (SOME (Short «Arith»))
                                                    [Con (SOME (Short «Shift_1»))
                                                       [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 1);
                                                        Lit (IntLit 1);
                                                        Con (SOME (Short «Imm_1»))
                                                          [Let (SOME «k»)
                                                             (App (Arith Sub IntT)
                                                                [App Opapp
                                                                   [Var
                                                                      (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                    Var (Short «v1»)];
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldeflen_size»));
                                                                    Var (Short «v2»)]])
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                (Var (Short «k»)))]]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Inst_1»))
                                                    [Con (SOME (Short «Arith»))
                                                       [Con (SOME (Short «Binop»))
                                                          [Con (SOME (Short «Add»)) []; Lit (IntLit 1); Lit (IntLit 1);
                                                           Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Const_1»)) [Lit (IntLit 2); Lit (IntLit 12)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Inst_1»))
                                                          [Con (SOME (Short «Arith»))
                                                             [Con (SOME (Short «Binop»))
                                                                [Con (SOME (Short «And»)) []; Lit (IntLit 6);
                                                                 Lit (IntLit 6);
                                                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «If»))
                                                             [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 6);
                                                              Con (SOME (Short «Imm_1»)) [Lit (IntLit 8)];
                                                              App Opapp
                                                                [Var (Short «stacklang_list_seq»);
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «Set»))
                                                                      [Con (SOME (Short «Temp»)) [Lit (Word8 0w)];
                                                                       Lit (IntLit 3)];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Set»))
                                                                         [Con (SOME (Short «Temp»)) [Lit (Word8 8w)];
                                                                          Lit (IntLit 4)];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Get»))
                                                                            [Lit (IntLit 3);
                                                                             Con (SOME (Short «Temp»)) [Lit (Word8 16w)]];
                                                                          Con (SOME (Short «::»))
                                                                            [Con (SOME (Short «Get»))
                                                                               [Lit (IntLit 4);
                                                                                Con (SOME (Short «Temp»))
                                                                                  [Lit (Word8 24w)]];
                                                                             Con (SOME (Short «::»))
                                                                               [Con (SOME (Short «Inst_1»))
                                                                                  [Con (SOME (Short «Arith»))
                                                                                     [Con (SOME (Short «Binop»))
                                                                                        [Con (SOME (Short «Or»)) [];
                                                                                         Lit (IntLit 6); Lit (IntLit 1);
                                                                                         Con (SOME (Short «Reg_1»))
                                                                                           [Lit (IntLit 1)]]]];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con (SOME (Short «Inst_1»))
                                                                                     [Con (SOME (Short «Arith»))
                                                                                        [Con (SOME (Short «Shift_1»))
                                                                                           [Con
                                                                                              (SOME
                                                                                                 (Long «Ast»
                                                                                                    (Short «Lsl»))) [];
                                                                                            Lit (IntLit 1);
                                                                                            Lit (IntLit 1);
                                                                                            Con (SOME (Short «Imm_1»))
                                                                                              [App Opapp
                                                                                                 [Var
                                                                                                    (Long «from_labProg»
                                                                                                       (Short
                                                                                                          «asm_arch_shift»));
                                                                                                  Var (Short «v1»)]]]]];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con (SOME (Short «Inst_1»))
                                                                                        [Con (SOME (Short «Arith»))
                                                                                           [Con (SOME (Short «Binop»))
                                                                                              [Con (SOME (Short «Sub»))
                                                                                                 []; Lit (IntLit 4);
                                                                                               Lit (IntLit 4);
                                                                                               Con
                                                                                                 (SOME (Short «Reg_1»))
                                                                                                 [Lit (IntLit 6)]]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con (SOME (Short «Inst_1»))
                                                                                           [Con (SOME (Short «Arith»))
                                                                                              [Con
                                                                                                 (SOME (Short «Binop»))
                                                                                                 [Con
                                                                                                    (SOME (Short «Sub»))
                                                                                                    []; Lit (IntLit 3);
                                                                                                  Lit (IntLit 3);
                                                                                                  Con
                                                                                                    (SOME
                                                                                                       (Short «Reg_1»))
                                                                                                    [Lit (IntLit 1)]]]];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con (SOME (Short «Set»))
                                                                                              [Con (SOME (Short «Temp»))
                                                                                                 [Lit (Word8 16w)];
                                                                                               Lit (IntLit 3)];
                                                                                            Con (SOME (Short «::»))
                                                                                              [Con (SOME (Short «Set»))
                                                                                                 [Con
                                                                                                    (SOME (Short «Temp»))
                                                                                                    [Lit (Word8 24w)];
                                                                                                  Lit (IntLit 4)];
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Inst_1»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Arith»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Binop»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Or»))
                                                                                                             [];
                                                                                                           Lit
                                                                                                             (IntLit 2);
                                                                                                           Lit
                                                                                                             (IntLit 0);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Reg_1»))
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   0)]]]];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short
                                                                                                             «Inst_1»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Arith»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Binop»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Or»))
                                                                                                                [];
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   4);
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   0);
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Reg_1»))
                                                                                                                [Lit
                                                                                                                   (IntLit
                                                                                                                      0)]]]];
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Inst_1»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Arith»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Binop»))
                                                                                                                [Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Or»))
                                                                                                                   [];
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      0);
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      6);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Reg_1»))
                                                                                                                   [Lit
                                                                                                                      (IntLit
                                                                                                                         6)]]]];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «stack_alloc_memcpy_code»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v1»)];
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Get»))
                                                                                                                [Lit
                                                                                                                   (IntLit
                                                                                                                      0);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Temp»))
                                                                                                                   [Lit
                                                                                                                      (Word8
                                                                                                                         24w)]];
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «::»))
                                                                                                                [Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Inst_1»))
                                                                                                                   [Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Arith»))
                                                                                                                      [Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Shift_1»))
                                                                                                                         [Con
                                                                                                                            (SOME
                                                                                                                               (Long
                                                                                                                                  «Ast»
                                                                                                                                  (Short
                                                                                                                                     «Lsl»)))
                                                                                                                            [];
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               0);
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               0);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Imm_1»))
                                                                                                                            [Lit
                                                                                                                               (IntLit
                                                                                                                                  2)]]]];
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «::»))
                                                                                                                   [Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Inst_1»))
                                                                                                                      [Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Mem»))
                                                                                                                         [Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Store»))
                                                                                                                            [];
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                               0);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Addr»))
                                                                                                                            [Lit
                                                                                                                               (IntLit
                                                                                                                                  4);
                                                                                                                             Lit
                                                                                                                               (IntLit
                                                                                                                                  0)]]];
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «::»))
                                                                                                                      [Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Get»))
                                                                                                                         [Lit
                                                                                                                            (IntLit
                                                                                                                               1);
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «Temp»))
                                                                                                                            [Lit
                                                                                                                               (Word8
                                                                                                                                  24w)]];
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «::»))
                                                                                                                         [App
                                                                                                                            Opapp
                                                                                                                            [App
                                                                                                                               Opapp
                                                                                                                               [App
                                                                                                                                  Opapp
                                                                                                                                  [Var
                                                                                                                                     (Short
                                                                                                                                        «stack_alloc_clear_top_inst»);
                                                                                                                                   Var
                                                                                                                                     (Short
                                                                                                                                        «v1»)];
                                                                                                                                Lit
                                                                                                                                  (IntLit
                                                                                                                                     5)];
                                                                                                                             Let
                                                                                                                               (SOME
                                                                                                                                  «k»)
                                                                                                                               (App
                                                                                                                                  (Arith
                                                                                                                                     Sub
                                                                                                                                     IntT)
                                                                                                                                  [App
                                                                                                                                     Opapp
                                                                                                                                     [Var
                                                                                                                                        (Short
                                                                                                                                           «data_to_word_small_shift_length»);
                                                                                                                                      Var
                                                                                                                                        (Short
                                                                                                                                           «v2»)];
                                                                                                                                   Lit
                                                                                                                                     (IntLit
                                                                                                                                        1)])
                                                                                                                               (If
                                                                                                                                  (App
                                                                                                                                     (Test
                                                                                                                                        (Compare
                                                                                                                                           Lt)
                                                                                                                                        IntT)
                                                                                                                                     [Var
                                                                                                                                        (Short
                                                                                                                                           «k»);
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                           0)])
                                                                                                                                  (Lit
                                                                                                                                     (IntLit
                                                                                                                                        0))
                                                                                                                                  (Var
                                                                                                                                     (Short
                                                                                                                                        «k»)))];
                                                                                                                          Con
                                                                                                                            (SOME
                                                                                                                               (Short
                                                                                                                                  «::»))
                                                                                                                            [Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «Inst_1»))
                                                                                                                               [Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «Arith»))
                                                                                                                                  [Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «Shift_1»))
                                                                                                                                     [Con
                                                                                                                                        (SOME
                                                                                                                                           (Long
                                                                                                                                              «Ast»
                                                                                                                                              (Short
                                                                                                                                                 «Lsl»)))
                                                                                                                                        [];
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                           1);
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                           1);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Imm_1»))
                                                                                                                                        [App
                                                                                                                                           Opapp
                                                                                                                                           [Var
                                                                                                                                              (Short
                                                                                                                                                 «data_to_word_shift_length»);
                                                                                                                                            Var
                                                                                                                                              (Short
                                                                                                                                                 «v2»)]]]]];
                                                                                                                             Con
                                                                                                                               (SOME
                                                                                                                                  (Short
                                                                                                                                     «::»))
                                                                                                                               [Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «Inst_1»))
                                                                                                                                  [Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «Arith»))
                                                                                                                                     [Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Binop»))
                                                                                                                                        [Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «Or»))
                                                                                                                                           [];
                                                                                                                                         Lit
                                                                                                                                           (IntLit
                                                                                                                                              5);
                                                                                                                                         Lit
                                                                                                                                           (IntLit
                                                                                                                                              5);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «Reg_1»))
                                                                                                                                           [Lit
                                                                                                                                              (IntLit
                                                                                                                                                 1)]]]];
                                                                                                                                Con
                                                                                                                                  (SOME
                                                                                                                                     (Short
                                                                                                                                        «::»))
                                                                                                                                  [Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «Get»))
                                                                                                                                     [Lit
                                                                                                                                        (IntLit
                                                                                                                                           3);
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Temp»))
                                                                                                                                        [Lit
                                                                                                                                           (Word8
                                                                                                                                              0w)]];
                                                                                                                                   Con
                                                                                                                                     (SOME
                                                                                                                                        (Short
                                                                                                                                           «::»))
                                                                                                                                     [Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «Get»))
                                                                                                                                        [Lit
                                                                                                                                           (IntLit
                                                                                                                                              4);
                                                                                                                                         Con
                                                                                                                                           (SOME
                                                                                                                                              (Short
                                                                                                                                                 «Temp»))
                                                                                                                                           [Lit
                                                                                                                                              (Word8
                                                                                                                                                 8w)]];
                                                                                                                                      Con
                                                                                                                                        (SOME
                                                                                                                                           (Short
                                                                                                                                              «[]»))
                                                                                                                                        []]]]]]]]]]]]]]]]]]]]]]]]];
                                                              App Opapp
                                                                [Var (Short «stacklang_list_seq»);
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «Inst_1»))
                                                                      [Con (SOME (Short «Arith»))
                                                                         [Con (SOME (Short «Binop»))
                                                                            [Con (SOME (Short «Or»)) []; Lit (IntLit 6);
                                                                             Lit (IntLit 1);
                                                                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Inst_1»))
                                                                         [Con (SOME (Short «Arith»))
                                                                            [Con (SOME (Short «Binop»))
                                                                               [Con (SOME (Short «Or»)) [];
                                                                                Lit (IntLit 2); Lit (IntLit 0);
                                                                                Con (SOME (Short «Reg_1»))
                                                                                  [Lit (IntLit 0)]]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Binop»))
                                                                                  [Con (SOME (Short «Or»)) [];
                                                                                   Lit (IntLit 0); Lit (IntLit 1);
                                                                                   Con (SOME (Short «Reg_1»))
                                                                                     [Lit (IntLit 1)]]]];
                                                                          Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var (Short «stack_alloc_memcpy_code»);
                                                                                Var (Short «v1»)];
                                                                             Con (SOME (Short «::»))
                                                                               [Con (SOME (Short «Inst_1»))
                                                                                  [Con (SOME (Short «Arith»))
                                                                                     [Con (SOME (Short «Binop»))
                                                                                        [Con (SOME (Short «Or»)) [];
                                                                                         Lit (IntLit 0); Lit (IntLit 6);
                                                                                         Con (SOME (Short «Reg_1»))
                                                                                           [Lit (IntLit 6)]]]];
                                                                                Con (SOME (Short «::»))
                                                                                  [Con (SOME (Short «Inst_1»))
                                                                                     [Con (SOME (Short «Arith»))
                                                                                        [Con (SOME (Short «Shift_1»))
                                                                                           [Con
                                                                                              (SOME
                                                                                                 (Long «Ast»
                                                                                                    (Short «Lsl»))) [];
                                                                                            Lit (IntLit 0);
                                                                                            Lit (IntLit 0);
                                                                                            Con (SOME (Short «Imm_1»))
                                                                                              [App Opapp
                                                                                                 [Var
                                                                                                    (Long «from_labProg»
                                                                                                       (Short
                                                                                                          «asm_arch_shift»));
                                                                                                  Var (Short «v1»)]]]]];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con (SOME (Short «Inst_1»))
                                                                                        [Con (SOME (Short «Arith»))
                                                                                           [Con (SOME (Short «Binop»))
                                                                                              [Con (SOME (Short «Sub»))
                                                                                                 []; Lit (IntLit 2);
                                                                                               Lit (IntLit 2);
                                                                                               Con
                                                                                                 (SOME (Short «Reg_1»))
                                                                                                 [Lit (IntLit 0)]]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con (SOME (Short «Inst_1»))
                                                                                           [Con (SOME (Short «Arith»))
                                                                                              [Con
                                                                                                 (SOME (Short «Binop»))
                                                                                                 [Con
                                                                                                    (SOME (Short «Or»))
                                                                                                    []; Lit (IntLit 0);
                                                                                                  Lit (IntLit 4);
                                                                                                  Con
                                                                                                    (SOME
                                                                                                       (Short «Reg_1»))
                                                                                                    [Lit (IntLit 4)]]]];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con (SOME (Short «Inst_1»))
                                                                                              [Con
                                                                                                 (SOME (Short «Arith»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Shift_1»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Long «Ast»
                                                                                                             (Short
                                                                                                                «Lsl»)))
                                                                                                       [];
                                                                                                     Lit (IntLit 0);
                                                                                                     Lit (IntLit 0);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «Imm_1»))
                                                                                                       [Lit (IntLit 2)]]]];
                                                                                            Con (SOME (Short «::»))
                                                                                              [Con
                                                                                                 (SOME (Short «Inst_1»))
                                                                                                 [Con
                                                                                                    (SOME (Short «Mem»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Store»))
                                                                                                       [];
                                                                                                     Lit (IntLit 0);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «Addr»))
                                                                                                       [Lit (IntLit 2);
                                                                                                        Lit (IntLit 0)]]];
                                                                                               Con (SOME (Short «::»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Inst_1»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Arith»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Binop»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Or»))
                                                                                                             [];
                                                                                                           Lit
                                                                                                             (IntLit 1);
                                                                                                           Lit
                                                                                                             (IntLit 4);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Reg_1»))
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   4)]]]];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
                                                                                                    [App Opapp
                                                                                                       [App Opapp
                                                                                                          [App Opapp
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «stack_alloc_clear_top_inst»);
                                                                                                              Var
                                                                                                                (Short
                                                                                                                   «v1»)];
                                                                                                           Lit
                                                                                                             (IntLit 5)];
                                                                                                        Let (SOME «k»)
                                                                                                          (App
                                                                                                             (Arith Sub
                                                                                                                IntT)
                                                                                                             [App Opapp
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «data_to_word_small_shift_length»);
                                                                                                                 Var
                                                                                                                   (Short
                                                                                                                      «v2»)];
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   1)])
                                                                                                          (If
                                                                                                             (App
                                                                                                                (Test
                                                                                                                   (Compare
                                                                                                                      Lt)
                                                                                                                   IntT)
                                                                                                                [Var
                                                                                                                   (Short
                                                                                                                      «k»);
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      0)])
                                                                                                             (Lit
                                                                                                                (IntLit
                                                                                                                   0))
                                                                                                             (Var
                                                                                                                (Short
                                                                                                                   «k»)))];
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «::»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Inst_1»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Arith»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Shift_1»))
                                                                                                                [Con
                                                                                                                   (SOME
                                                                                                                      (Long
                                                                                                                         «Ast»
                                                                                                                         (Short
                                                                                                                            «Lsl»)))
                                                                                                                   [];
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      1);
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      1);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Imm_1»))
                                                                                                                   [App
                                                                                                                      Opapp
                                                                                                                      [Var
                                                                                                                         (Short
                                                                                                                            «data_to_word_shift_length»);
                                                                                                                       Var
                                                                                                                         (Short
                                                                                                                            «v2»)]]]]];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Inst_1»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Arith»))
                                                                                                                [Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Binop»))
                                                                                                                   [Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Or»))
                                                                                                                      [];
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                         5);
                                                                                                                    Lit
                                                                                                                      (IntLit
                                                                                                                         5);
                                                                                                                    Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Reg_1»))
                                                                                                                      [Lit
                                                                                                                         (IntLit
                                                                                                                            1)]]]];
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «::»))
                                                                                                             [Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «Inst_1»))
                                                                                                                [Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Arith»))
                                                                                                                   [Con
                                                                                                                      (SOME
                                                                                                                         (Short
                                                                                                                            «Binop»))
                                                                                                                      [Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Add»))
                                                                                                                         [];
                                                                                                                       Lit
                                                                                                                         (IntLit
                                                                                                                            4);
                                                                                                                       Lit
                                                                                                                         (IntLit
                                                                                                                            4);
                                                                                                                       Con
                                                                                                                         (SOME
                                                                                                                            (Short
                                                                                                                               «Reg_1»))
                                                                                                                         [Lit
                                                                                                                            (IntLit
                                                                                                                               6)]]]];
                                                                                                              Con
                                                                                                                (SOME
                                                                                                                   (Short
                                                                                                                      «[]»))
                                                                                                                []]]]]]]]]]]]]]]]]];
                                                           Con (SOME (Short «[]»)) []]]]]]]]];
                                   Con (SOME (Short «[]»)) []]]]]]]]]])) -/
def stack_alloc_word_gen_gc_move_code_v : v :=
  Closure (merge_env from_stackProg_env_21 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "If"))))
        [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 5)),
          Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
          Con (some («namespace».Short (implode (lit "Skip_1")))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                    [Con (some («namespace».Short (implode (lit "Arith"))))
                        [Con (some («namespace».Short (implode (lit "Binop"))))
                            [Con (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 0)),
                              Lit (IntLit (int_of_num 5)),
                              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 5))]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Get"))))
                        [Lit (IntLit (int_of_num 1)), Con (some («namespace».Short (implode (lit "Currheap")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_shift_length"))),
                                              Ident («namespace».Short (implode (lit "v2")))]]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsl")))))
                                            [],
                                          Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_shift")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                [Lit (IntLit (int_of_num 1))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Mem"))))
                                            [Con (some («namespace».Short (implode (lit "Load")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Addr"))))
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "If"))))
                                            [Con (some («namespace».Short (implode (lit "Test")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 3))],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lsr")))))
                                                                    [],
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                                    [Lit (IntLit (int_of_num 2))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                [Con
                                                                    (some («namespace».Short (implode (lit "Shift_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Lsl")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Imm_1"))))
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_shift_length"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))]]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "stack_alloc_clear_top_inst"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (IntLit (int_of_num 5))],
                                                                  Let (some (implode (lit "k")))
                                                                    (App (Arith ast.Sub IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit
                                                                                    "data_to_word_small_shift_length"))),
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (IntLit (int_of_num 1))])
                                                                    (ast.If
                                                                      (App (Test (Compare Lt) IntT)
                                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                                          Lit (IntLit (int_of_num 0))])
                                                                      (Lit (IntLit (int_of_num 0)))
                                                                      (Ident («namespace».Short (implode (lit "k")))))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Arith"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Or"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 5)),
                                                                              Lit (IntLit (int_of_num 5)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Reg_1"))))
                                                                                [Lit (IntLit (int_of_num 1))]]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                                [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                                  Lit (IntLit (int_of_num 6)),
                                                                  Lit (IntLit (int_of_num 1)),
                                                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                    [Lit (IntLit (int_of_num 1))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                [Con
                                                                    (some («namespace».Short (implode (lit "Shift_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short (implode (lit "Lsr")))))
                                                                        [],
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Lit (IntLit (int_of_num 1)),
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Imm_1"))))
                                                                        [Let (some (implode (lit "k")))
                                                                            (App (Arith ast.Sub IntT)
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "asm_arch_width_bits")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v1")))],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))]])
                                                                            (ast.If
                                                                              (App (Test (Compare Lt) IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "k"))),
                                                                                  Lit (IntLit (int_of_num 0))])
                                                                              (Lit (IntLit (int_of_num 0)))
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "k")))))]]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Binop"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Add"))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Imm_1"))))
                                                                            [Lit (IntLit (int_of_num 1))]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Const_1"))))
                                                                        [Lit (IntLit (int_of_num 2)),
                                                                          Lit (IntLit (int_of_num 12))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Inst_1"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Arith"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Binop"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "And"))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 6)),
                                                                                  Lit (IntLit (int_of_num 6)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Reg_1"))))
                                                                                    [Lit (IntLit (int_of_num 2))]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "If"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Equal_1"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 6)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Imm_1"))))
                                                                                [Lit (IntLit (int_of_num 8))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "stacklang_list_seq"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Set"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Temp"))))
                                                                                            [Lit (Word8 (n2w 0))],
                                                                                          Lit (IntLit (int_of_num 3))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Set"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Temp"))))
                                                                                                [Lit (Word8 (n2w 8))],
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 4))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Get"))))
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 3)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Temp"))))
                                                                                                    [Lit
                                                                                                        (Word8
                                                                                                          (n2w 16))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "Get"))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            4)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Temp"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                24))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Inst_1"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Arith"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Binop"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Or"))))
                                                                                                                    [],
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        6)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        1)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Reg_1"))))
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            1))]]]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Inst_1"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Arith"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Shift_1"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Ast"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Lsl")))))
                                                                                                                        [],
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            1)),
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            1)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Imm_1"))))
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "asm_arch_shift")))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1")))]]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Inst_1"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Arith"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Binop"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Sub"))))
                                                                                                                            [],
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                4)),
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                4)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Reg_1"))))
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    6))]]]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Inst_1"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Arith"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Binop"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Sub"))))
                                                                                                                                [],
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    3)),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    3)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Reg_1"))))
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        1))]]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Set"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Temp"))))
                                                                                                                            [Lit
                                                                                                                                (Word8
                                                                                                                                  (n2w
                                                                                                                                    16))],
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                3))],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Set"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Temp"))))
                                                                                                                                [Lit
                                                                                                                                    (Word8
                                                                                                                                      (n2w
                                                                                                                                        24))],
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    4))],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Inst_1"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Arith"))))
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Binop"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Or"))))
                                                                                                                                            [],
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                2)),
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                0)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Reg_1"))))
                                                                                                                                            [Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    0))]]]],
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Inst_1"))))
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Arith"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Binop"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Or"))))
                                                                                                                                                [],
                                                                                                                                              Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    4)),
                                                                                                                                              Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    0)),
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Reg_1"))))
                                                                                                                                                [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        0))]]]],
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Inst_1"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Arith"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Binop"))))
                                                                                                                                                [Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Or"))))
                                                                                                                                                    [],
                                                                                                                                                  Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        0)),
                                                                                                                                                  Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        6)),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Reg_1"))))
                                                                                                                                                    [Lit
                                                                                                                                                        (IntLit
                                                                                                                                                          (int_of_num
                                                                                                                                                            6))]]]],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "stack_alloc_memcpy_code"))),
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v1")))],
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "::"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Get"))))
                                                                                                                                                [Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        0)),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Temp"))))
                                                                                                                                                    [Lit
                                                                                                                                                        (Word8
                                                                                                                                                          (n2w
                                                                                                                                                            24))]],
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "::"))))
                                                                                                                                                [Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Inst_1"))))
                                                                                                                                                    [Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Arith"))))
                                                                                                                                                        [Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "Shift_1"))))
                                                                                                                                                            [Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Long
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "Ast"))
                                                                                                                                                                    («namespace».Short
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "Lsl")))))
                                                                                                                                                                [],
                                                                                                                                                              Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    0)),
                                                                                                                                                              Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    0)),
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "Imm_1"))))
                                                                                                                                                                [Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                      (int_of_num
                                                                                                                                                                        2))]]]],
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "::"))))
                                                                                                                                                    [Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Inst_1"))))
                                                                                                                                                        [Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "Mem"))))
                                                                                                                                                            [Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "Store"))))
                                                                                                                                                                [],
                                                                                                                                                              Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    0)),
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "Addr"))))
                                                                                                                                                                [Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                      (int_of_num
                                                                                                                                                                        4)),
                                                                                                                                                                  Lit
                                                                                                                                                                    (IntLit
                                                                                                                                                                      (int_of_num
                                                                                                                                                                        0))]]],
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "::"))))
                                                                                                                                                        [Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "Get"))))
                                                                                                                                                            [Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    1)),
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "Temp"))))
                                                                                                                                                                [Lit
                                                                                                                                                                    (Word8
                                                                                                                                                                      (n2w
                                                                                                                                                                        24))]],
                                                                                                                                                          Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "::"))))
                                                                                                                                                            [App
                                                                                                                                                                Opapp
                                                                                                                                                                [App
                                                                                                                                                                    Opapp
                                                                                                                                                                    [App
                                                                                                                                                                        Opapp
                                                                                                                                                                        [Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "stack_alloc_clear_top_inst"))),
                                                                                                                                                                          Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "v1")))],
                                                                                                                                                                      Lit
                                                                                                                                                                        (IntLit
                                                                                                                                                                          (int_of_num
                                                                                                                                                                            5))],
                                                                                                                                                                  Let
                                                                                                                                                                    (some
                                                                                                                                                                      (implode
                                                                                                                                                                        (lit
                                                                                                                                                                          "k")))
                                                                                                                                                                    (App
                                                                                                                                                                      (Arith
                                                                                                                                                                        ast.Sub
                                                                                                                                                                        IntT)
                                                                                                                                                                      [App
                                                                                                                                                                          Opapp
                                                                                                                                                                          [Ident
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "data_to_word_small_shift_length"))),
                                                                                                                                                                            Ident
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "v2")))],
                                                                                                                                                                        Lit
                                                                                                                                                                          (IntLit
                                                                                                                                                                            (int_of_num
                                                                                                                                                                              1))])
                                                                                                                                                                    (ast.If
                                                                                                                                                                      (App
                                                                                                                                                                        (Test
                                                                                                                                                                          (Compare
                                                                                                                                                                            Lt)
                                                                                                                                                                          IntT)
                                                                                                                                                                        [Ident
                                                                                                                                                                            («namespace».Short
                                                                                                                                                                              (implode
                                                                                                                                                                                (lit
                                                                                                                                                                                  "k"))),
                                                                                                                                                                          Lit
                                                                                                                                                                            (IntLit
                                                                                                                                                                              (int_of_num
                                                                                                                                                                                0))])
                                                                                                                                                                      (Lit
                                                                                                                                                                        (IntLit
                                                                                                                                                                          (int_of_num
                                                                                                                                                                            0)))
                                                                                                                                                                      (Ident
                                                                                                                                                                        («namespace».Short
                                                                                                                                                                          (implode
                                                                                                                                                                            (lit
                                                                                                                                                                              "k")))))],
                                                                                                                                                              Con
                                                                                                                                                                (some
                                                                                                                                                                  («namespace».Short
                                                                                                                                                                    (implode
                                                                                                                                                                      (lit
                                                                                                                                                                        "::"))))
                                                                                                                                                                [Con
                                                                                                                                                                    (some
                                                                                                                                                                      («namespace».Short
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "Inst_1"))))
                                                                                                                                                                    [Con
                                                                                                                                                                        (some
                                                                                                                                                                          («namespace».Short
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "Arith"))))
                                                                                                                                                                        [Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "Shift_1"))))
                                                                                                                                                                            [Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Long
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "Ast"))
                                                                                                                                                                                    («namespace».Short
                                                                                                                                                                                      (implode
                                                                                                                                                                                        (lit
                                                                                                                                                                                          "Lsl")))))
                                                                                                                                                                                [],
                                                                                                                                                                              Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                  (int_of_num
                                                                                                                                                                                    1)),
                                                                                                                                                                              Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                  (int_of_num
                                                                                                                                                                                    1)),
                                                                                                                                                                              Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "Imm_1"))))
                                                                                                                                                                                [App
                                                                                                                                                                                    Opapp
                                                                                                                                                                                    [Ident
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "data_to_word_shift_length"))),
                                                                                                                                                                                      Ident
                                                                                                                                                                                        («namespace».Short
                                                                                                                                                                                          (implode
                                                                                                                                                                                            (lit
                                                                                                                                                                                              "v2")))]]]]],
                                                                                                                                                                  Con
                                                                                                                                                                    (some
                                                                                                                                                                      («namespace».Short
                                                                                                                                                                        (implode
                                                                                                                                                                          (lit
                                                                                                                                                                            "::"))))
                                                                                                                                                                    [Con
                                                                                                                                                                        (some
                                                                                                                                                                          («namespace».Short
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "Inst_1"))))
                                                                                                                                                                        [Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "Arith"))))
                                                                                                                                                                            [Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "Binop"))))
                                                                                                                                                                                [Con
                                                                                                                                                                                    (some
                                                                                                                                                                                      («namespace».Short
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "Or"))))
                                                                                                                                                                                    [],
                                                                                                                                                                                  Lit
                                                                                                                                                                                    (IntLit
                                                                                                                                                                                      (int_of_num
                                                                                                                                                                                        5)),
                                                                                                                                                                                  Lit
                                                                                                                                                                                    (IntLit
                                                                                                                                                                                      (int_of_num
                                                                                                                                                                                        5)),
                                                                                                                                                                                  Con
                                                                                                                                                                                    (some
                                                                                                                                                                                      («namespace».Short
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "Reg_1"))))
                                                                                                                                                                                    [Lit
                                                                                                                                                                                        (IntLit
                                                                                                                                                                                          (int_of_num
                                                                                                                                                                                            1))]]]],
                                                                                                                                                                      Con
                                                                                                                                                                        (some
                                                                                                                                                                          («namespace».Short
                                                                                                                                                                            (implode
                                                                                                                                                                              (lit
                                                                                                                                                                                "::"))))
                                                                                                                                                                        [Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "Get"))))
                                                                                                                                                                            [Lit
                                                                                                                                                                                (IntLit
                                                                                                                                                                                  (int_of_num
                                                                                                                                                                                    3)),
                                                                                                                                                                              Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "Temp"))))
                                                                                                                                                                                [Lit
                                                                                                                                                                                    (Word8
                                                                                                                                                                                      (n2w
                                                                                                                                                                                        0))]],
                                                                                                                                                                          Con
                                                                                                                                                                            (some
                                                                                                                                                                              («namespace».Short
                                                                                                                                                                                (implode
                                                                                                                                                                                  (lit
                                                                                                                                                                                    "::"))))
                                                                                                                                                                            [Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "Get"))))
                                                                                                                                                                                [Lit
                                                                                                                                                                                    (IntLit
                                                                                                                                                                                      (int_of_num
                                                                                                                                                                                        4)),
                                                                                                                                                                                  Con
                                                                                                                                                                                    (some
                                                                                                                                                                                      («namespace».Short
                                                                                                                                                                                        (implode
                                                                                                                                                                                          (lit
                                                                                                                                                                                            "Temp"))))
                                                                                                                                                                                    [Lit
                                                                                                                                                                                        (Word8
                                                                                                                                                                                          (n2w
                                                                                                                                                                                            8))]],
                                                                                                                                                                              Con
                                                                                                                                                                                (some
                                                                                                                                                                                  («namespace».Short
                                                                                                                                                                                    (implode
                                                                                                                                                                                      (lit
                                                                                                                                                                                        "[]"))))
                                                                                                                                                                                []]]]]]]]]]]]]]]]]]]]]]]]],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "stacklang_list_seq"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inst_1"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Arith"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Binop"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "Or"))))
                                                                                                    [],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 6)),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Reg_1"))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            1))]]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Inst_1"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Arith"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Binop"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Or"))))
                                                                                                        [],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            2)),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Reg_1"))))
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0))]]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Inst_1"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Arith"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Binop"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Or"))))
                                                                                                            [],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                0)),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                1)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Reg_1"))))
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    1))]]]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "stack_alloc_memcpy_code"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v1")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Inst_1"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Arith"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Binop"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Or"))))
                                                                                                                    [],
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        0)),
                                                                                                                  Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        6)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Reg_1"))))
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            6))]]]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Inst_1"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Arith"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Shift_1"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Ast"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Lsl")))))
                                                                                                                        [],
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0)),
                                                                                                                      Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            0)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Imm_1"))))
                                                                                                                        [App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "asm_arch_shift")))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v1")))]]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Inst_1"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Arith"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Binop"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Sub"))))
                                                                                                                            [],
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                2)),
                                                                                                                          Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                2)),
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Reg_1"))))
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0))]]]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Inst_1"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Arith"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Binop"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Or"))))
                                                                                                                                [],
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    0)),
                                                                                                                              Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    4)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Reg_1"))))
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        4))]]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Inst_1"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Arith"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Shift_1"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Long
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Ast"))
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "Lsl")))))
                                                                                                                                    [],
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        0)),
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        0)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Imm_1"))))
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            2))]]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "::"))))
                                                                                                                        [Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "Inst_1"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Mem"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Store"))))
                                                                                                                                    [],
                                                                                                                                  Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        0)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Addr"))))
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            2)),
                                                                                                                                      Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            0))]]],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "Inst_1"))))
                                                                                                                                [Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "Arith"))))
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Binop"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Or"))))
                                                                                                                                            [],
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                1)),
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                4)),
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Reg_1"))))
                                                                                                                                            [Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    4))]]]],
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [App
                                                                                                                                        Opapp
                                                                                                                                        [App
                                                                                                                                            Opapp
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "stack_alloc_clear_top_inst"))),
                                                                                                                                              Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "v1")))],
                                                                                                                                          Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                5))],
                                                                                                                                      Let
                                                                                                                                        (some
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "k")))
                                                                                                                                        (App
                                                                                                                                          (Arith
                                                                                                                                            ast.Sub
                                                                                                                                            IntT)
                                                                                                                                          [App
                                                                                                                                              Opapp
                                                                                                                                              [Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "data_to_word_small_shift_length"))),
                                                                                                                                                Ident
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "v2")))],
                                                                                                                                            Lit
                                                                                                                                              (IntLit
                                                                                                                                                (int_of_num
                                                                                                                                                  1))])
                                                                                                                                        (ast.If
                                                                                                                                          (App
                                                                                                                                            (Test
                                                                                                                                              (Compare
                                                                                                                                                Lt)
                                                                                                                                              IntT)
                                                                                                                                            [Ident
                                                                                                                                                («namespace».Short
                                                                                                                                                  (implode
                                                                                                                                                    (lit
                                                                                                                                                      "k"))),
                                                                                                                                              Lit
                                                                                                                                                (IntLit
                                                                                                                                                  (int_of_num
                                                                                                                                                    0))])
                                                                                                                                          (Lit
                                                                                                                                            (IntLit
                                                                                                                                              (int_of_num
                                                                                                                                                0)))
                                                                                                                                          (Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "k")))))],
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "Inst_1"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Arith"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Shift_1"))))
                                                                                                                                                [Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Long
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Ast"))
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "Lsl")))))
                                                                                                                                                    [],
                                                                                                                                                  Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        1)),
                                                                                                                                                  Lit
                                                                                                                                                    (IntLit
                                                                                                                                                      (int_of_num
                                                                                                                                                        1)),
                                                                                                                                                  Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Imm_1"))))
                                                                                                                                                    [App
                                                                                                                                                        Opapp
                                                                                                                                                        [Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "data_to_word_shift_length"))),
                                                                                                                                                          Ident
                                                                                                                                                            («namespace».Short
                                                                                                                                                              (implode
                                                                                                                                                                (lit
                                                                                                                                                                  "v2")))]]]]],
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "::"))))
                                                                                                                                        [Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Inst_1"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Arith"))))
                                                                                                                                                [Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Binop"))))
                                                                                                                                                    [Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Or"))))
                                                                                                                                                        [],
                                                                                                                                                      Lit
                                                                                                                                                        (IntLit
                                                                                                                                                          (int_of_num
                                                                                                                                                            5)),
                                                                                                                                                      Lit
                                                                                                                                                        (IntLit
                                                                                                                                                          (int_of_num
                                                                                                                                                            5)),
                                                                                                                                                      Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Reg_1"))))
                                                                                                                                                        [Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                1))]]]],
                                                                                                                                          Con
                                                                                                                                            (some
                                                                                                                                              («namespace».Short
                                                                                                                                                (implode
                                                                                                                                                  (lit
                                                                                                                                                    "::"))))
                                                                                                                                            [Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Inst_1"))))
                                                                                                                                                [Con
                                                                                                                                                    (some
                                                                                                                                                      («namespace».Short
                                                                                                                                                        (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Arith"))))
                                                                                                                                                    [Con
                                                                                                                                                        (some
                                                                                                                                                          («namespace».Short
                                                                                                                                                            (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Binop"))))
                                                                                                                                                        [Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "Add"))))
                                                                                                                                                            [],
                                                                                                                                                          Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                4)),
                                                                                                                                                          Lit
                                                                                                                                                            (IntLit
                                                                                                                                                              (int_of_num
                                                                                                                                                                4)),
                                                                                                                                                          Con
                                                                                                                                                            (some
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "Reg_1"))))
                                                                                                                                                            [Lit
                                                                                                                                                                (IntLit
                                                                                                                                                                  (int_of_num
                                                                                                                                                                    6))]]]],
                                                                                                                                              Con
                                                                                                                                                (some
                                                                                                                                                  («namespace».Short
                                                                                                                                                    (implode
                                                                                                                                                      (lit
                                                                                                                                                        "[]"))))
                                                                                                                                                []]]]]]]]]]]]]]]]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]))

/- HOL4: from_stackProg_env_22 =
  write «stack_alloc_word_gen_gc_move_code» stack_alloc_word_gen_gc_move_code_v from_stackProg_env_21 -/
def from_stackProg_env_22 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_code")) stack_alloc_word_gen_gc_move_code_v from_stackProg_env_21

/- HOL4: stack_alloc_word_gen_gc_move_bitmap_code_v =
  Closure (merge_env from_stackProg_env_22 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notlower»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 2)];
              Con (SOME (Short «If»))
                [Con (SOME (Short «Test»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Shift_1»))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Stackloadany»)) [Lit (IntLit 5); Lit (IntLit 8)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Shift_1»))
                                  [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Stackstoreany»)) [Lit (IntLit 5); Lit (IntLit 8)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                            Con (SOME (Short «Imm_1»))
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                   Con (SOME (Short «[]»)) []]]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_bitmap_code_v : v :=
  Closure (merge_env from_stackProg_env_22 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notlower")))) [], Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 2))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 7)),
                  Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Stackloadany"))))
                            [Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 8))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lsr")))))
                                            [],
                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [Lit (IntLit (int_of_num 1))]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "stack_alloc_word_gen_gc_move_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Stackstoreany"))))
                                        [Lit (IntLit (int_of_num 5)), Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              Ident («namespace».Short (implode (lit "v1")))]]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_23 =
  write «stack_alloc_word_gen_gc_move_bitmap_code» stack_alloc_word_gen_gc_move_bitmap_code_v from_stackProg_env_22 -/
def from_stackProg_env_23 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_bitmap_code")) stack_alloc_word_gen_gc_move_bitmap_code_v
    from_stackProg_env_22

/- HOL4: stack_alloc_word_gen_gc_move_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_23 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Nottest»)) []; Lit (IntLit 0); Con (SOME (Short «Reg_1»)) [Lit (IntLit 0)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Bitmapload»)) [Lit (IntLit 7); Lit (IntLit 9)];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_bitmap_code»); Var (Short «v1»)];
                          Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Bitmapload»)) [Lit (IntLit 0); Lit (IntLit 9)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Add»)) []; Lit (IntLit 9); Lit (IntLit 9);
                                      Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 0); Lit (IntLit 0);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)]; Lit (IntLit 1)])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]]; Con (SOME (Short «[]»)) []]]]]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_23 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 0)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 0))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Bitmapload"))))
                        [Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 9))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_alloc_word_gen_gc_move_bitmap_code"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Bitmapload"))))
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 9))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                              Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 9)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 1))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            Lit (IntLit (int_of_num 1))])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_24 =
  write «stack_alloc_word_gen_gc_move_bitmaps_code» stack_alloc_word_gen_gc_move_bitmaps_code_v from_stackProg_env_23 -/
def from_stackProg_env_24 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_bitmaps_code")) stack_alloc_word_gen_gc_move_bitmaps_code_v
    from_stackProg_env_23

/- HOL4: stack_alloc_word_gen_gc_move_roots_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_24 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Nottest»)) []; Lit (IntLit 9); Con (SOME (Short «Reg_1»)) [Lit (IntLit 9)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Arith»))
                         [Con (SOME (Short «Binop»))
                            [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 9);
                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 9)]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Sub»)) []; Lit (IntLit 9); Lit (IntLit 9);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_bitmaps_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Stackloadany»)) [Lit (IntLit 9); Lit (IntLit 8)];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_roots_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_24 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 9)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 9))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Arith"))))
                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                [Con (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 0)),
                                  Lit (IntLit (int_of_num 9)),
                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                    [Lit (IntLit (int_of_num 9))]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                      Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 9)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "stack_alloc_word_gen_gc_move_bitmaps_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Stackloadany"))))
                                        [Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_25 =
  write «stack_alloc_word_gen_gc_move_roots_bitmaps_code» stack_alloc_word_gen_gc_move_roots_bitmaps_code_v
    from_stackProg_env_24 -/
def from_stackProg_env_25 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_roots_bitmaps_code"))
    stack_alloc_word_gen_gc_move_roots_bitmaps_code_v from_stackProg_env_24

/- HOL4: stack_alloc_word_gen_gc_move_list_code_v =
  Closure (merge_env from_stackProg_env_25 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Load»)) []; Lit (IntLit 5);
                          Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Sub»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [App Opapp
                            [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_code»); Var (Short «v1»)];
                             Var (Short «v2»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store»)) []; Lit (IntLit 5);
                                   Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Binop»))
                                        [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                         Con (SOME (Short «Imm_1»))
                                           [App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_list_code_v : v :=
  Closure (merge_env from_stackProg_env_25 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 0))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 5)),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "stack_alloc_word_gen_gc_move_code"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Mem"))))
                                        [Con (some («namespace».Short (implode (lit "Store")))) [],
                                          Lit (IntLit (int_of_num 5)),
                                          Con (some («namespace».Short (implode (lit "Addr"))))
                                            [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                  Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                          Ident («namespace».Short (implode (lit "v1")))]]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_26 =
  write «stack_alloc_word_gen_gc_move_list_code» stack_alloc_word_gen_gc_move_list_code_v from_stackProg_env_25 -/
def from_stackProg_env_26 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_list_code")) stack_alloc_word_gen_gc_move_list_code_v
    from_stackProg_env_25

/- HOL4: stack_alloc_word_gen_gc_move_data_code_v =
  Closure (merge_env from_stackProg_env_26 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 3); Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Load»)) []; Lit (IntLit 7);
                          Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «If»))
                         [Con (SOME (Short «Test»)) []; Lit (IntLit 7); Con (SOME (Short «Imm_1»)) [Lit (IntLit 4)];
                          App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v2»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                            Con (SOME (Short «Imm_1»))
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp
                                           [Var (Short «stack_alloc_word_gen_gc_move_list_code»); Var (Short «v1»)];
                                         Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                          App Opapp
                            [Var (Short «stacklang_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Shift_1»))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                         Con (SOME (Short «Imm_1»))
                                           [Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     Var (Short «v1»)];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v2»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Add»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Shift_1»))
                                              [Con (SOME (Long «Ast» (Short «Lsl»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                               Con (SOME (Short «Imm_1»))
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                     Var (Short «v1»)]]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Inst_1»))
                                           [Con (SOME (Short «Arith»))
                                              [Con (SOME (Short «Binop»))
                                                 [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                                  Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)]]]];
                                         Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «[]»)) []]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_data_code_v : v :=
  Closure (merge_env from_stackProg_env_26 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 3)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 8))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "If"))))
                            [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 4))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                Ident («namespace».Short (implode (lit "v2")))]])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                              Ident («namespace».Short (implode (lit "v1")))]]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "stack_alloc_word_gen_gc_move_list_code"))),
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    [],
                                                  Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                    [Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                Ident («namespace».Short (implode (lit "v2")))]])
                                                        (ast.If
                                                          (App (Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "k"))),
                                                              Lit (IntLit (int_of_num 0))])
                                                          (Lit (IntLit (int_of_num 0)))
                                                          (Ident («namespace».Short (implode (lit "k")))))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [Lit (IntLit (int_of_num 1))]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsl")))))
                                                            [],
                                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "asm_arch_shift")))),
                                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                                            [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                              Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                                [Lit (IntLit (int_of_num 7))]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_27 =
  write «stack_alloc_word_gen_gc_move_data_code» stack_alloc_word_gen_gc_move_data_code_v from_stackProg_env_26 -/
def from_stackProg_env_27 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_data_code")) stack_alloc_word_gen_gc_move_data_code_v
    from_stackProg_env_26

/- HOL4: stack_alloc_word_gen_gc_move_refs_code_v =
  Closure (merge_env from_stackProg_env_27 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 0); Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)];
              App Opapp
                [Var (Short «stacklang_list_seq»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Inst_1»))
                      [Con (SOME (Short «Mem»))
                         [Con (SOME (Short «Load»)) []; Lit (IntLit 7);
                          Con (SOME (Short «Addr»)) [Lit (IntLit 8); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Shift_1»))
                               [Con (SOME (Long «Ast» (Short «Lsr»))) []; Lit (IntLit 7); Lit (IntLit 7);
                                Con (SOME (Short «Imm_1»))
                                  [Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v1»)];
                                         App Opapp
                                           [Var
                                              (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                            Var (Short «v2»)]])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Arith»))
                               [Con (SOME (Short «Binop»))
                                  [Con (SOME (Short «Add»)) []; Lit (IntLit 8); Lit (IntLit 8);
                                   Con (SOME (Short «Imm_1»))
                                     [App Opapp [Var (Long «from_labProg» (Short «asm_arch_bytes»)); Var (Short «v1»)]]]]];
                          Con (SOME (Short «::»))
                            [App Opapp
                               [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_list_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Get»)) [Lit (IntLit 0); Con (SOME (Short «Temp»)) [Lit (Word8 32w)]];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_refs_code_v : v :=
  Closure (merge_env from_stackProg_env_27 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 0)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 8))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Mem"))))
                            [Con (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Addr"))))
                                [Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 0))]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                                    Ident («namespace».Short (implode (lit "v2")))]])
                                            (ast.If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Add")))) [],
                                          Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 8)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "asm_arch_bytes")))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "stack_alloc_word_gen_gc_move_list_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Get"))))
                                        [Lit (IntLit (int_of_num 0)),
                                          Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 32))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_28 =
  write «stack_alloc_word_gen_gc_move_refs_code» stack_alloc_word_gen_gc_move_refs_code_v from_stackProg_env_27 -/
def from_stackProg_env_28 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_refs_code")) stack_alloc_word_gen_gc_move_refs_code_v
    from_stackProg_env_27

/- HOL4: stack_alloc_word_gen_gc_move_loop_code_v =
  Closure (merge_env from_stackProg_env_28 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Nottest»)) []; Lit (IntLit 7); Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)];
              Con (SOME (Short «If»))
                [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1); Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [App Opapp
                         [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_data_code»); Var (Short «v1»)];
                          Var (Short «v2»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Get»)) [Lit (IntLit 5); Con (SOME (Short «Temp»)) [Lit (Word8 16w)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Get»)) [Lit (IntLit 7); Con (SOME (Short «Temp»)) [Lit (Word8 32w)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Binop»))
                                        [Con (SOME (Short «Or»)) []; Lit (IntLit 1); Lit (IntLit 7);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 7)]]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Short «Inst_1»))
                                     [Con (SOME (Short «Arith»))
                                        [Con (SOME (Short «Binop»))
                                           [Con (SOME (Short «Or»)) []; Lit (IntLit 2); Lit (IntLit 5);
                                            Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Binop»))
                                              [Con (SOME (Short «Sub»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 5)]]]];
                                      Con (SOME (Short «[]»)) []]]]]]]];
                 App Opapp
                   [Var (Short «stacklang_list_seq»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Inst_1»))
                         [Con (SOME (Short «Arith»))
                            [Con (SOME (Short «Binop»))
                               [Con (SOME (Short «Or»)) []; Lit (IntLit 0); Lit (IntLit 1);
                                Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Set»)) [Con (SOME (Short «Temp»)) [Lit (Word8 48w)]; Lit (IntLit 8)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Arith»))
                                  [Con (SOME (Short «Binop»))
                                     [Con (SOME (Short «Or»)) []; Lit (IntLit 8); Lit (IntLit 2);
                                      Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Set»)) [Con (SOME (Short «Temp»)) [Lit (Word8 40w)]; Lit (IntLit 8)];
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [App Opapp [Var (Short «stack_alloc_word_gen_gc_move_refs_code»); Var (Short «v1»)];
                                      Var (Short «v2»)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Short «Inst_1»))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Binop»))
                                              [Con (SOME (Short «Or»)) []; Lit (IntLit 7); Lit (IntLit 8);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Short «Get»))
                                           [Lit (IntLit 1); Con (SOME (Short «Temp»)) [Lit (Word8 40w)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Short «Get»))
                                              [Lit (IntLit 2); Con (SOME (Short «Temp»)) [Lit (Word8 40w)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Set»))
                                                 [Con (SOME (Short «Temp»)) [Lit (Word8 32w)]; Lit (IntLit 2)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Short «Get»))
                                                    [Lit (IntLit 2); Con (SOME (Short «Temp»)) [Lit (Word8 16w)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Short «Inst_1»))
                                                       [Con (SOME (Short «Arith»))
                                                          [Con (SOME (Short «Binop»))
                                                             [Con (SOME (Short «Or»)) []; Lit (IntLit 3);
                                                              Lit (IntLit 3);
                                                              Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Short «Inst_1»))
                                                          [Con (SOME (Short «Arith»))
                                                             [Con (SOME (Short «Binop»))
                                                                [Con (SOME (Short «Or»)) []; Lit (IntLit 4);
                                                                 Lit (IntLit 4);
                                                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 4)]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Short «Inst_1»))
                                                             [Con (SOME (Short «Arith»))
                                                                [Con (SOME (Short «Binop»))
                                                                   [Con (SOME (Short «Or»)) []; Lit (IntLit 7);
                                                                    Lit (IntLit 1);
                                                                    Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]]]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Short «Inst_1»))
                                                                [Con (SOME (Short «Arith»))
                                                                   [Con (SOME (Short «Binop»))
                                                                      [Con (SOME (Short «Sub»)) []; Lit (IntLit 7);
                                                                       Lit (IntLit 7);
                                                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 2)]]]];
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Short «Get»))
                                                                   [Lit (IntLit 8);
                                                                    Con (SOME (Short «Temp»)) [Lit (Word8 48w)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «Inst_1»))
                                                                      [Con (SOME (Short «Arith»))
                                                                         [Con (SOME (Short «Binop»))
                                                                            [Con (SOME (Short «Or»)) []; Lit (IntLit 5);
                                                                             Lit (IntLit 8);
                                                                             Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)]]]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Inst_1»))
                                                                         [Con (SOME (Short «Arith»))
                                                                            [Con (SOME (Short «Binop»))
                                                                               [Con (SOME (Short «Sub»)) [];
                                                                                Lit (IntLit 5); Lit (IntLit 5);
                                                                                Con (SOME (Short «Reg_1»))
                                                                                  [Lit (IntLit 3)]]]];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Binop»))
                                                                                  [Con (SOME (Short «Or»)) [];
                                                                                   Lit (IntLit 7); Lit (IntLit 7);
                                                                                   Con (SOME (Short «Reg_1»))
                                                                                     [Lit (IntLit 5)]]]];
                                                                          Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_move_loop_code_v : v :=
  Closure (merge_env from_stackProg_env_28 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Nottest")))) [], Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 7))],
              Con (some («namespace».Short (implode (lit "If"))))
                [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 1)),
                  Con (some («namespace».Short (implode (lit "Reg_1")))) [Lit (IntLit (int_of_num 2))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "stack_alloc_word_gen_gc_move_data_code"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Get"))))
                                [Lit (IntLit (int_of_num 5)),
                                  Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 16))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Get"))))
                                    [Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 32))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                        [Con (some («namespace».Short (implode (lit "Arith"))))
                                            [Con (some («namespace».Short (implode (lit "Binop"))))
                                                [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                  Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 7)),
                                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                    [Lit (IntLit (int_of_num 7))]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                      Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 5)),
                                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                        [Lit (IntLit (int_of_num 5))]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                            [Lit (IntLit (int_of_num 5))]]]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Binop"))))
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 1)),
                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                        [Lit (IntLit (int_of_num 1))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Set"))))
                                [Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 48))],
                                  Lit (IntLit (int_of_num 8))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
                                              Lit (IntLit (int_of_num 8)), Lit (IntLit (int_of_num 2)),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                [Lit (IntLit (int_of_num 2))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Set"))))
                                        [Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 40))],
                                          Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "stack_alloc_word_gen_gc_move_refs_code"))),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 8)),
                                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                            [Lit (IntLit (int_of_num 8))]]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con (some («namespace».Short (implode (lit "Get"))))
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Con (some («namespace».Short (implode (lit "Temp"))))
                                                        [Lit (Word8 (n2w 40))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con (some («namespace».Short (implode (lit "Get"))))
                                                        [Lit (IntLit (int_of_num 2)),
                                                          Con (some («namespace».Short (implode (lit "Temp"))))
                                                            [Lit (Word8 (n2w 40))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Set"))))
                                                            [Con (some («namespace».Short (implode (lit "Temp"))))
                                                                [Lit (Word8 (n2w 32))],
                                                              Lit (IntLit (int_of_num 2))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con (some («namespace».Short (implode (lit "Get"))))
                                                                [Lit (IntLit (int_of_num 2)),
                                                                  Con (some («namespace».Short (implode (lit "Temp"))))
                                                                    [Lit (Word8 (n2w 16))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Arith"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Binop"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Or"))))
                                                                                [],
                                                                              Lit (IntLit (int_of_num 3)),
                                                                              Lit (IntLit (int_of_num 3)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Reg_1"))))
                                                                                [Lit (IntLit (int_of_num 3))]]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Inst_1"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Arith"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Binop"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Or"))))
                                                                                    [],
                                                                                  Lit (IntLit (int_of_num 4)),
                                                                                  Lit (IntLit (int_of_num 4)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Reg_1"))))
                                                                                    [Lit (IntLit (int_of_num 4))]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Inst_1"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Arith"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Binop"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Or"))))
                                                                                        [],
                                                                                      Lit (IntLit (int_of_num 7)),
                                                                                      Lit (IntLit (int_of_num 1)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Reg_1"))))
                                                                                        [Lit
                                                                                            (IntLit (int_of_num 1))]]]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Inst_1"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Arith"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Binop"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "Sub"))))
                                                                                            [],
                                                                                          Lit (IntLit (int_of_num 7)),
                                                                                          Lit (IntLit (int_of_num 7)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Reg_1"))))
                                                                                            [Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 2))]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Get"))))
                                                                                    [Lit (IntLit (int_of_num 8)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Temp"))))
                                                                                        [Lit (Word8 (n2w 48))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Inst_1"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Arith"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Binop"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "Or"))))
                                                                                                    [],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 5)),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 8)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Reg_1"))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            8))]]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Inst_1"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Arith"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Binop"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Sub"))))
                                                                                                        [],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            5)),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            5)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Reg_1"))))
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                3))]]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Inst_1"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Arith"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Binop"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Or"))))
                                                                                                            [],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                7)),
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                7)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Reg_1"))))
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    5))]]]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]]]]]]]]]]]]]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_29 =
  write «stack_alloc_word_gen_gc_move_loop_code» stack_alloc_word_gen_gc_move_loop_code_v from_stackProg_env_28 -/
def from_stackProg_env_29 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_move_loop_code")) stack_alloc_word_gen_gc_move_loop_code_v
    from_stackProg_env_28

end from_stackProg
