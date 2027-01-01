import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Ag32.Ag32Config
import CakeML.Compiler.Backend.Arm7.Arm7Config
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Backend.Arm8.ExportArm8
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.Export
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.Mips.MipsConfig
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.Riscv.RiscvConfig
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.FromStackProg
import CakeML.Compiler.Bootstrap.Translation.FromWordProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.RegAllocProg
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BalancedMap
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
import CakeML.Prelude.RegexpCompiler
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
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Compiler.Bootstrap.Translation.Generated.RegAllocProg3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_wordProg
open HOL
open AstProg (DEC_TYPE SHIFT_TYPE)
open MapProg (BALANCED_MAP_TYPE)
open ag32Prog (ASM_BINOP_TYPE ASM_CMP_TYPE ASM_INST_TYPE ASM_MEMOP_TYPE ASM_REG_IMM_TYPE)
open ag32_config (ag32_backend_config ag32_names)
open arm7_config (arm7_backend_config arm7_names)
open arm8_config (arm8_backend_config arm8_names)
open asm (binop cmp inst memop reg_imm)
open ast (Andalso App Arith Aw8alloc BoolT CharT Compare Con CopyStrStr Equality Explode FromTo Fun Geq Gt Ident Implode IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit StrT Strcat Strlen Strsub Test VfromList Vsub W8 Word8 WordT arith dec div_round lop op opb pat prim_type shift test word_size)
open backend (prim_src_config)
open backend_common (metadata)
open backend_passes (Bvi Bvl Clos Data Flat Lab Source Stack Word any_prog)
open balanced_map (balanced_map delta empty ratio)
open clos_known (default_inline_factor)
open clos_to_bvl (max_app_limit)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE DATALANG_PROG_TYPE FLATLANG_EXP_TYPE)
open export_arm8 (arm8_code_buffer)
open from_labProg (BACKEND_CONFIG_TYPE LABLANG_SEC_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE)
open from_stackProg (STACKLANG_PROG_TYPE STACKLANG_STORE_NAME_TYPE)
open hol_baseProg (LOCATION_LOCN_TYPE SPTREE_SPT_TYPE)
open labLang (sec)
open location (Locs locn locs)
open mips_config (mips_backend_config mips_names)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE VECTOR_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open presLang (default_tap_config tap_config)
open reg_allocProg (reg_allocProg_env_149)
open regexp_compiler (vector)
open riscv_config (riscv_backend_config riscv_names)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open stackLang (store_name)
open std_prelude (OPTION_TYPE)
open wordLang (Alloc Assign Break Call Const Continue DataBufferWrite Get Inst Install Load LocValue Lookup Loop Move MustTerminate Op OpCurrHeap PtrEq Return Set ShareInst Shift Skip Store StoreConsts Tick Var raise_stub_location store_consts_stub_location)
open word_copy (copy_state empty_eq)
open word_cse (empty_data knowledge)
open word_inst (is_const rm_const)
open word_simp (int_op rewrite_duplicate_if_max_reassoc)
open word_to_stack (perf_call_suffix perf_rbp perf_rsp)
open x64_config (x64_backend_config x64_names)

/- HOL4: from_wordProg_env =
  write_cons «Shift_2» (3,TypeStamp «Shift_2» 145 5)
    (write_cons «Op» (2,TypeStamp «Op» 145 4)
       (write_cons «Load_1» (1,TypeStamp «Load_1» 145 3)
          (write_cons «Lookup» (1,TypeStamp «Lookup» 145 2)
             (write_cons «Var_1» (1,TypeStamp «Var_1» 145 1)
                (write_cons «Const_2» (1,TypeStamp «Const_2» 145 0) empty_env))))) -/
def from_wordProg_env : sem_env v :=
  write_cons (implode (lit "Shift_2")) (3, TypeStamp (implode (lit "Shift_2")) 145 5)
    (write_cons (implode (lit "Op")) (2, TypeStamp (implode (lit "Op")) 145 4)
      (write_cons (implode (lit "Load_1")) (1, TypeStamp (implode (lit "Load_1")) 145 3)
        (write_cons (implode (lit "Lookup")) (1, TypeStamp (implode (lit "Lookup")) 145 2)
          (write_cons (implode (lit "Var_1")) (1, TypeStamp (implode (lit "Var_1")) 145 1)
            (write_cons (implode (lit "Const_2")) (1, TypeStamp (implode (lit "Const_2")) 145 0) empty_env)))))

/- HOL4: from_wordProg_env_0 =
  write_cons «Ptreq» (5,TypeStamp «Ptreq» 146 25)
    (write_cons «Shareinst» (3,TypeStamp «Shareinst» 146 24)
       (write_cons «Ffi» (6,TypeStamp «Ffi» 146 23)
          (write_cons «Databufferwrite» (2,TypeStamp «Databufferwrite» 146 22)
             (write_cons «Install» (6,TypeStamp «Install» 146 21)
                (write_cons «Locvalue» (2,TypeStamp «Locvalue» 146 20)
                   (write_cons «Opcurrheap» (3,TypeStamp «Opcurrheap» 146 19)
                      (write_cons «Tick» (0,TypeStamp «Tick» 146 18)
                         (write_cons «Continue» (1,TypeStamp «Continue» 146 17)
                            (write_cons «Break» (1,TypeStamp «Break» 146 16)
                               (write_cons «Return_1» (2,TypeStamp «Return_1» 146 15)
                                  (write_cons «Raise» (1,TypeStamp «Raise» 146 14)
                                     (write_cons «Storeconsts» (5,TypeStamp «Storeconsts» 146 13)
                                        (write_cons «Alloc» (2,TypeStamp «Alloc» 146 12)
                                           (write_cons «Loop» (3,TypeStamp «Loop» 146 11)
                                              (write_cons «If» (5,TypeStamp «If» 146 10)
                                                 (write_cons «Seq_2» (2,TypeStamp «Seq_2» 146 9)
                                                    (write_cons «Call_1» (4,TypeStamp «Call_1» 146 8)
                                                       (write_cons «Mustterminate» (1,TypeStamp «Mustterminate» 146 7)
                                                          (write_cons «Store_1» (2,TypeStamp «Store_1» 146 6)
                                                             (write_cons «Set_1» (2,TypeStamp «Set_1» 146 5)
                                                                (write_cons «Get» (2,TypeStamp «Get» 146 4)
                                                                   (write_cons «Assign» (2,TypeStamp «Assign» 146 3)
                                                                      (write_cons «Inst_1» (1,TypeStamp «Inst_1» 146 2)
                                                                         (write_cons «Move» (2,TypeStamp «Move» 146 1)
                                                                            (write_cons «Skip_1»
                                                                               (0,TypeStamp «Skip_1» 146 0)
                                                                               from_wordProg_env))))))))))))))))))))))))) -/
def from_wordProg_env_0 : sem_env v :=
  write_cons (implode (lit "Ptreq")) (5, TypeStamp (implode (lit "Ptreq")) 146 25)
    (write_cons (implode (lit "Shareinst")) (3, TypeStamp (implode (lit "Shareinst")) 146 24)
      (write_cons (implode (lit "Ffi")) (6, TypeStamp (implode (lit "Ffi")) 146 23)
        (write_cons (implode (lit "Databufferwrite")) (2, TypeStamp (implode (lit "Databufferwrite")) 146 22)
          (write_cons (implode (lit "Install")) (6, TypeStamp (implode (lit "Install")) 146 21)
            (write_cons (implode (lit "Locvalue")) (2, TypeStamp (implode (lit "Locvalue")) 146 20)
              (write_cons (implode (lit "Opcurrheap")) (3, TypeStamp (implode (lit "Opcurrheap")) 146 19)
                (write_cons (implode (lit "Tick")) (0, TypeStamp (implode (lit "Tick")) 146 18)
                  (write_cons (implode (lit "Continue")) (1, TypeStamp (implode (lit "Continue")) 146 17)
                    (write_cons (implode (lit "Break")) (1, TypeStamp (implode (lit "Break")) 146 16)
                      (write_cons (implode (lit "Return_1")) (2, TypeStamp (implode (lit "Return_1")) 146 15)
                        (write_cons (implode (lit "Raise")) (1, TypeStamp (implode (lit "Raise")) 146 14)
                          (write_cons (implode (lit "Storeconsts")) (5, TypeStamp (implode (lit "Storeconsts")) 146 13)
                            (write_cons (implode (lit "Alloc")) (2, TypeStamp (implode (lit "Alloc")) 146 12)
                              (write_cons (implode (lit "Loop")) (3, TypeStamp (implode (lit "Loop")) 146 11)
                                (write_cons (implode (lit "If")) (5, TypeStamp (implode (lit "If")) 146 10)
                                  (write_cons (implode (lit "Seq_2")) (2, TypeStamp (implode (lit "Seq_2")) 146 9)
                                    (write_cons (implode (lit "Call_1")) (4, TypeStamp (implode (lit "Call_1")) 146 8)
                                      (write_cons (implode (lit "Mustterminate"))
                                        (1, TypeStamp (implode (lit "Mustterminate")) 146 7)
                                        (write_cons (implode (lit "Store_1"))
                                          (2, TypeStamp (implode (lit "Store_1")) 146 6)
                                          (write_cons (implode (lit "Set_1"))
                                            (2, TypeStamp (implode (lit "Set_1")) 146 5)
                                            (write_cons (implode (lit "Get")) (2, TypeStamp (implode (lit "Get")) 146 4)
                                              (write_cons (implode (lit "Assign"))
                                                (2, TypeStamp (implode (lit "Assign")) 146 3)
                                                (write_cons (implode (lit "Inst_1"))
                                                  (1, TypeStamp (implode (lit "Inst_1")) 146 2)
                                                  (write_cons (implode (lit "Move"))
                                                    (2, TypeStamp (implode (lit "Move")) 146 1)
                                                    (write_cons (implode (lit "Skip_1"))
                                                      (0, TypeStamp (implode (lit "Skip_1")) 146 0)
                                                      from_wordProg_env)))))))))))))))))))))))))

/- HOL4: word_cse_map_insert_v =
  Recclosure (merge_env from_wordProg_env_0 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_map_insert»,«v6»,
      Fun «v5»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v5»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v1»)];
                    App Opapp [App Opapp [Var (Short «word_cse_map_insert»); Var (Short «v3»)]; Var (Short «v5»)]])])]))]
    «word_cse_map_insert» -/
def word_cse_map_insert_v : v :=
  Recclosure (merge_env from_wordProg_env_0 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_map_insert"), implode (lit "v6"),
        Fun (implode (lit "v5"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v5")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_map_insert"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v5")))]])])]))]
    (implode (lit "word_cse_map_insert"))

/- HOL4: from_wordProg_env_1 = write «word_cse_map_insert» word_cse_map_insert_v from_wordProg_env_0 -/
def from_wordProg_env_1 : sem_env v :=
  write (implode (lit "word_cse_map_insert")) word_cse_map_insert_v from_wordProg_env_0

/- HOL4: balanced_map_lookup_v =
  Recclosure (merge_env from_wordProg_env_1 (merge_env reg_allocProg_env_149 init_env))
    [(«balanced_map_lookup»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                  [(Pcon (SOME (Short «Less»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v2»)]);
                   (Pcon (SOME (Short «Equal»)) [],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
                   (Pcon (SOME (Short «Greater»)) [],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «v6»)]; Var (Short «v7»)];
                       Var (Short «v1»)])])])))] «balanced_map_lookup» -/
def balanced_map_lookup_v : v :=
  Recclosure (merge_env from_wordProg_env_1 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "balanced_map_lookup"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                      Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    [(Pcon (some («namespace».Short (implode (lit "Less")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v2")))]),
                      (Pcon (some («namespace».Short (implode (lit "Equal")))) [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v3")))]),
                      (Pcon (some («namespace».Short (implode (lit "Greater")))) [],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v1")))])])])))]
    (implode (lit "balanced_map_lookup"))

/- HOL4: from_wordProg_env_2 = write «balanced_map_lookup» balanced_map_lookup_v from_wordProg_env_1 -/
def from_wordProg_env_2 : sem_env v :=
  write (implode (lit "balanced_map_lookup")) balanced_map_lookup_v from_wordProg_env_1

/- HOL4: word_cse_listcmp_v =
  Recclosure (merge_env from_wordProg_env_2 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_listcmp»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Equal»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Less»)) [])]);
            (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Greater»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                 If (App (Test Equal IntT) [Var (Short «v6»); Var (Short «v4»)])
                   (App Opapp [App Opapp [Var (Short «word_cse_listcmp»); Var (Short «v5»)]; Var (Short «v3»)])
                   (If (App (Test (Compare Gt) IntT) [Var (Short «v6»); Var (Short «v4»)])
                      (Con (SOME (Short «Greater»)) []) (Con (SOME (Short «Less»)) [])))])]))] «word_cse_listcmp» -/
def word_cse_listcmp_v : v :=
  Recclosure (merge_env from_wordProg_env_2 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_listcmp"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Equal")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Less")))) [])]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Greater")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      ast.If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v4")))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_cse_listcmp"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v3")))])
                        (ast.If
                          (App (Test (Compare Gt) IntT)
                            [Ident («namespace».Short (implode (lit "v6"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Con (some («namespace».Short (implode (lit "Greater")))) [])
                          (Con (some («namespace».Short (implode (lit "Less")))) [])))])]))]
    (implode (lit "word_cse_listcmp"))

/- HOL4: from_wordProg_env_3 = write «word_cse_listcmp» word_cse_listcmp_v from_wordProg_env_2 -/
def from_wordProg_env_3 : sem_env v :=
  write (implode (lit "word_cse_listcmp")) word_cse_listcmp_v from_wordProg_env_2

/- HOL4: balanced_map_singleton_v =
  Closure (merge_env from_wordProg_env_3 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Bin»))
          [Lit (IntLit 1); Var (Short «v1»); Var (Short «v2»); Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []])) -/
def balanced_map_singleton_v : v :=
  Closure (merge_env from_wordProg_env_3 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Bin"))))
        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1"))),
          Ident («namespace».Short (implode (lit "v2"))), Con (some («namespace».Short (implode (lit "Tip")))) [],
          Con (some («namespace».Short (implode (lit "Tip")))) []]))

/- HOL4: from_wordProg_env_4 = write «balanced_map_singleton» balanced_map_singleton_v from_wordProg_env_3 -/
def from_wordProg_env_4 : sem_env v :=
  write (implode (lit "balanced_map_singleton")) balanced_map_singleton_v from_wordProg_env_3

/- HOL4: NUM ratio balanced_map_ratio_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_4 (merge_env reg_allocProg_env_149 init_env))
      (Lit (IntLit 2)) (build_state (refs ++ refs') po') balanced_map_ratio_v ∧
    (no_change_refs (Lit (IntLit 2)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def balanced_map_ratio_v : v := (HOL.Aux.specPick fun x => NUM ratio x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_4 (merge_env reg_allocProg_env_149 init_env))
          (Lit (IntLit (int_of_num 2))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 2))) → refs' = [])).val

/- HOL4: from_wordProg_env_5 = write «balanced_map_ratio» balanced_map_ratio_v from_wordProg_env_4 -/
def from_wordProg_env_5 : sem_env v :=
  write (implode (lit "balanced_map_ratio")) balanced_map_ratio_v from_wordProg_env_4

/- HOL4: balanced_map_size_v =
  Closure (merge_env from_wordProg_env_5 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Tip»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def balanced_map_size_v : v :=
  Closure (merge_env from_wordProg_env_5 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Tip")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Bin"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_wordProg_env_6 = write «balanced_map_size» balanced_map_size_v from_wordProg_env_5 -/
def from_wordProg_env_6 : sem_env v :=
  write (implode (lit "balanced_map_size")) balanced_map_size_v from_wordProg_env_5

/- HOL4: NUM delta balanced_map_delta_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_6 (merge_env reg_allocProg_env_149 init_env))
      (Lit (IntLit 3)) (build_state (refs ++ refs') po') balanced_map_delta_v ∧
    (no_change_refs (Lit (IntLit 3)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def balanced_map_delta_v : v := (HOL.Aux.specPick fun x => NUM delta x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_6 (merge_env reg_allocProg_env_149 init_env))
          (Lit (IntLit (int_of_num 3))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 3))) → refs' = [])).val

/- HOL4: from_wordProg_env_7 = write «balanced_map_delta» balanced_map_delta_v from_wordProg_env_6 -/
def from_wordProg_env_7 : sem_env v :=
  write (implode (lit "balanced_map_delta")) balanced_map_delta_v from_wordProg_env_6

/- HOL4: balanced_map_balancel_v =
  Closure (merge_env from_wordProg_env_7 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Fun «v42»
       (Fun «v43»
          (Fun «v44»
             (Mat (Var (Short «v43»))
                [(Pcon (SOME (Short «Tip»)) [],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                      Con (SOME (Short «Bin»))
                        [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v5»)]; Var (Short «v41»); Var (Short «v42»);
                         Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Bin»))
                           [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]])]);
                 (Pcon (SOME (Short «Bin»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Mat (Var (Short «v37»))
                        [(Pcon (SOME (Short «Tip»)) [],
                          Mat (Var (Short «v36»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 2); Var (Short «v41»); Var (Short «v42»);
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»);
                                    Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Tip»)) []]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v9»); Var (Short «v8»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v39»); Var (Short «v38»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]])]);
                         (Pcon (SOME (Short «Bin»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                          Mat (Var (Short «v36»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v39»); Var (Short «v38»);
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                    Var (Short «v16»)];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                              If
                                (App (Test (Compare Lt) IntT)
                                   [Var (Short «v15»);
                                    App (Arith Mul IntT) [Var (Short «balanced_map_ratio»); Var (Short «v20»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v39»);
                                    Var (Short «v38»);
                                    Con (SOME (Short «Bin»))
                                      [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                       Var (Short «v16»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v15»)]; Var (Short «v41»);
                                       Var (Short «v42»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
                                          Var (Short «v11»)]; Con (SOME (Short «Tip»)) []]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v14»);
                                    Var (Short «v13»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)];
                                          App Opapp [Var (Short «balanced_map_size»); Var (Short «v12»)]];
                                       Var (Short «v39»); Var (Short «v38»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»);
                                          Var (Short «v16»)]; Var (Short «v12»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [Lit (IntLit 1);
                                          App Opapp [Var (Short «balanced_map_size»); Var (Short «v11»)]];
                                       Var (Short «v41»); Var (Short «v42»); Var (Short «v11»);
                                       Con (SOME (Short «Tip»)) []]]))])]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                      If
                        (App (Test (Compare Gt) IntT)
                           [Var (Short «v40»);
                            App (Arith Mul IntT) [Var (Short «balanced_map_delta»); Var (Short «v35»)]])
                        (Mat (Var (Short «v37»))
                           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                            (Pcon (SOME (Short «Bin»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                             Mat (Var (Short «v36»))
                               [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                                (Pcon (SOME (Short «Bin»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                                 If
                                   (App (Test (Compare Lt) IntT)
                                      [Var (Short «v25»);
                                       App (Arith Mul IntT) [Var (Short «balanced_map_ratio»); Var (Short «v30»)]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v35»)];
                                             Var (Short «v25»)]; Var (Short «v41»); Var (Short «v42»);
                                          Var (Short «v36»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                                             Var (Short «v31»)]]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v24»); Var (Short «v23»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v30»)];
                                             App Opapp [Var (Short «balanced_map_size»); Var (Short «v22»)]];
                                          Var (Short «v39»); Var (Short «v38»); Var (Short «v37»); Var (Short «v22»)];
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v35»)];
                                             App Opapp [Var (Short «balanced_map_size»); Var (Short «v21»)]];
                                          Var (Short «v41»); Var (Short «v42»); Var (Short «v21»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                                             Var (Short «v31»)]]]))])])
                        (Con (SOME (Short «Bin»))
                           [App (Arith Add IntT)
                              [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                            Var (Short «v41»); Var (Short «v42»);
                            Con (SOME (Short «Bin»))
                              [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                               Var (Short «v36»)];
                            Con (SOME (Short «Bin»))
                              [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                               Var (Short «v31»)]]))])])))) -/
def balanced_map_balancel_v : v :=
  Closure (merge_env from_wordProg_env_7 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Fun (implode (lit "v42"))
      (Fun (implode (lit "v43"))
        (Fun (implode (lit "v44"))
          (Mat (Ident («namespace».Short (implode (lit "v43"))))
            [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                Mat (Ident («namespace».Short (implode (lit "v44"))))
                  [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                      Con (some («namespace».Short (implode (lit "Bin"))))
                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                          Ident («namespace».Short (implode (lit "v42"))),
                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                          Con (some («namespace».Short (implode (lit "Tip")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Bin"))))
                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                          Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Bin"))))
                        [App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v41"))),
                          Ident («namespace».Short (implode (lit "v42"))),
                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                          Con (some («namespace».Short (implode (lit "Bin"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v4"))),
                              Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Bin"))))
                  [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                    Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Mat (Ident («namespace».Short (implode (lit "v44"))))
                  [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v37"))))
                        [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                            Mat (Ident («namespace».Short (implode (lit "v36"))))
                              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v41"))),
                                      Ident («namespace».Short (implode (lit "v42"))),
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v39"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []],
                                      Con (some («namespace».Short (implode (lit "Tip")))) []]),
                                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                                      Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 3)), Ident («namespace».Short (implode (lit "v9"))),
                                      Ident («namespace».Short (implode (lit "v8"))),
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v39"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []],
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                                          Ident («namespace».Short (implode (lit "v42"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []]])]),
                          (Pcon (some («namespace».Short (implode (lit "Bin"))))
                              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                                Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Mat (Ident («namespace».Short (implode (lit "v36"))))
                              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 3)), Ident («namespace».Short (implode (lit "v39"))),
                                      Ident («namespace».Short (implode (lit "v38"))),
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Ident («namespace».Short (implode (lit "v20"))),
                                          Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17"))),
                                          Ident («namespace».Short (implode (lit "v16")))],
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                                          Ident («namespace».Short (implode (lit "v42"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []]]),
                                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                                      Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                  ast.If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "v15"))),
                                        App (Arith ast.Mul IntT)
                                          [Ident («namespace».Short (implode (lit "balanced_map_ratio"))),
                                            Ident («namespace».Short (implode (lit "v20")))]])
                                    (Con (some («namespace».Short (implode (lit "Bin"))))
                                      [App (Arith ast.Add IntT)
                                          [Lit (IntLit (int_of_num 1)),
                                            Ident («namespace».Short (implode (lit "v40")))],
                                        Ident («namespace».Short (implode (lit "v39"))),
                                        Ident («namespace».Short (implode (lit "v38"))),
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Ident («namespace».Short (implode (lit "v19"))),
                                            Ident («namespace».Short (implode (lit "v18"))),
                                            Ident («namespace».Short (implode (lit "v17"))),
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v41"))),
                                            Ident («namespace».Short (implode (lit "v42"))),
                                            Con (some («namespace».Short (implode (lit "Bin"))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Ident («namespace».Short (implode (lit "v14"))),
                                                Ident («namespace».Short (implode (lit "v13"))),
                                                Ident («namespace».Short (implode (lit "v12"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Con (some («namespace».Short (implode (lit "Tip")))) []]])
                                    (Con (some («namespace».Short (implode (lit "Bin"))))
                                      [App (Arith ast.Add IntT)
                                          [Lit (IntLit (int_of_num 1)),
                                            Ident («namespace».Short (implode (lit "v40")))],
                                        Ident («namespace».Short (implode (lit "v14"))),
                                        Ident («namespace».Short (implode (lit "v13"))),
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [App (Arith ast.Add IntT)
                                                  [Lit (IntLit (int_of_num 1)),
                                                    Ident («namespace».Short (implode (lit "v20")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                    Ident («namespace».Short (implode (lit "v12")))]],
                                            Ident («namespace».Short (implode (lit "v39"))),
                                            Ident («namespace».Short (implode (lit "v38"))),
                                            Con (some («namespace».Short (implode (lit "Bin"))))
                                              [Ident («namespace».Short (implode (lit "v20"))),
                                                Ident («namespace».Short (implode (lit "v19"))),
                                                Ident («namespace».Short (implode (lit "v18"))),
                                                Ident («namespace».Short (implode (lit "v17"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                    Ident («namespace».Short (implode (lit "v11")))]],
                                            Ident («namespace».Short (implode (lit "v41"))),
                                            Ident («namespace».Short (implode (lit "v42"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con (some («namespace».Short (implode (lit "Tip")))) []]]))])]),
                    (Pcon (some («namespace».Short (implode (lit "Bin"))))
                        [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                          Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                      ast.If
                        (App (Test (Compare Gt) IntT)
                          [Ident («namespace».Short (implode (lit "v40"))),
                            App (Arith ast.Mul IntT)
                              [Ident («namespace».Short (implode (lit "balanced_map_delta"))),
                                Ident («namespace».Short (implode (lit "v35")))]])
                        (Mat (Ident («namespace».Short (implode (lit "v37"))))
                          [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                              Con (some («namespace».Short (implode (lit "Tip")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                                  Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                              Mat (Ident («namespace».Short (implode (lit "v36"))))
                                [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                    Con (some («namespace».Short (implode (lit "Tip")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                      [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                                        Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                        Pvar (implode (lit "v21"))],
                                    ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v25"))),
                                          App (Arith ast.Mul IntT)
                                            [Ident («namespace».Short (implode (lit "balanced_map_ratio"))),
                                              Ident («namespace».Short (implode (lit "v30")))]])
                                      (Con (some («namespace».Short (implode (lit "Bin"))))
                                        [App (Arith ast.Add IntT)
                                            [App (Arith ast.Add IntT)
                                                [Lit (IntLit (int_of_num 1)),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v39"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Ident («namespace».Short (implode (lit "v37"))),
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  Ident («namespace».Short (implode (lit "v25")))],
                                              Ident («namespace».Short (implode (lit "v41"))),
                                              Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v36"))),
                                              Con (some («namespace».Short (implode (lit "Bin"))))
                                                [Ident («namespace».Short (implode (lit "v35"))),
                                                  Ident («namespace».Short (implode (lit "v34"))),
                                                  Ident («namespace».Short (implode (lit "v33"))),
                                                  Ident («namespace».Short (implode (lit "v32"))),
                                                  Ident («namespace».Short (implode (lit "v31")))]]])
                                      (Con (some («namespace».Short (implode (lit "Bin"))))
                                        [App (Arith ast.Add IntT)
                                            [App (Arith ast.Add IntT)
                                                [Lit (IntLit (int_of_num 1)),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v24"))),
                                          Ident («namespace».Short (implode (lit "v23"))),
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v30")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                      Ident («namespace».Short (implode (lit "v22")))]],
                                              Ident («namespace».Short (implode (lit "v39"))),
                                              Ident («namespace».Short (implode (lit "v38"))),
                                              Ident («namespace».Short (implode (lit "v37"))),
                                              Ident («namespace».Short (implode (lit "v22")))],
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v35")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                      Ident («namespace».Short (implode (lit "v21")))]],
                                              Ident («namespace».Short (implode (lit "v41"))),
                                              Ident («namespace».Short (implode (lit "v42"))),
                                              Ident («namespace».Short (implode (lit "v21"))),
                                              Con (some («namespace».Short (implode (lit "Bin"))))
                                                [Ident («namespace».Short (implode (lit "v35"))),
                                                  Ident («namespace».Short (implode (lit "v34"))),
                                                  Ident («namespace».Short (implode (lit "v33"))),
                                                  Ident («namespace».Short (implode (lit "v32"))),
                                                  Ident («namespace».Short (implode (lit "v31")))]]]))])])
                        (Con (some («namespace».Short (implode (lit "Bin"))))
                          [App (Arith ast.Add IntT)
                              [App (Arith ast.Add IntT)
                                  [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v40")))],
                                Ident («namespace».Short (implode (lit "v35")))],
                            Ident («namespace».Short (implode (lit "v41"))),
                            Ident («namespace».Short (implode (lit "v42"))),
                            Con (some («namespace».Short (implode (lit "Bin"))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Ident («namespace».Short (implode (lit "v39"))),
                                Ident («namespace».Short (implode (lit "v38"))),
                                Ident («namespace».Short (implode (lit "v37"))),
                                Ident («namespace».Short (implode (lit "v36")))],
                            Con (some («namespace».Short (implode (lit "Bin"))))
                              [Ident («namespace».Short (implode (lit "v35"))),
                                Ident («namespace».Short (implode (lit "v34"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32"))),
                                Ident («namespace».Short (implode (lit "v31")))]]))])]))))

/- HOL4: from_wordProg_env_8 = write «balanced_map_balancel» balanced_map_balancel_v from_wordProg_env_7 -/
def from_wordProg_env_8 : sem_env v :=
  write (implode (lit "balanced_map_balancel")) balanced_map_balancel_v from_wordProg_env_7

/- HOL4: balanced_map_balancer_v =
  Closure (merge_env from_wordProg_env_8 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Fun «v42»
       (Fun «v43»
          (Fun «v44»
             (Mat (Var (Short «v43»))
                [(Pcon (SOME (Short «Tip»)) [],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                         Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
                      Mat (Var (Short «v17»))
                        [(Pcon (SOME (Short «Tip»)) [],
                          Mat (Var (Short «v16»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 2); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                                    Con (SOME (Short «Tip»)) []; Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v19»); Var (Short «v18»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
                                    Var (Short «v1»)]])]);
                         (Pcon (SOME (Short «Bin»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                          Mat (Var (Short «v16»))
                            [(Pcon (SOME (Short «Tip»)) [],
                              Con (SOME (Short «Bin»))
                                [Lit (IntLit 3); Var (Short «v14»); Var (Short «v13»);
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []];
                                 Con (SOME (Short «Bin»))
                                   [Lit (IntLit 1); Var (Short «v19»); Var (Short «v18»); Con (SOME (Short «Tip»)) [];
                                    Con (SOME (Short «Tip»)) []]]);
                             (Pcon (SOME (Short «Bin»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                              If
                                (App (Test (Compare Lt) IntT)
                                   [Var (Short «v15»);
                                    App (Arith Mul IntT) [Var (Short «balanced_map_ratio»); Var (Short «v10»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)]; Var (Short «v19»);
                                    Var (Short «v18»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v15»)]; Var (Short «v41»);
                                       Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
                                          Var (Short «v11»)]];
                                    Con (SOME (Short «Bin»))
                                      [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                       Var (Short «v6»)]])
                                (Con (SOME (Short «Bin»))
                                   [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v20»)]; Var (Short «v14»);
                                    Var (Short «v13»);
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [Lit (IntLit 1);
                                          App Opapp [Var (Short «balanced_map_size»); Var (Short «v12»)]];
                                       Var (Short «v41»); Var (Short «v42»); Con (SOME (Short «Tip»)) [];
                                       Var (Short «v12»)];
                                    Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v10»)];
                                          App Opapp [Var (Short «balanced_map_size»); Var (Short «v11»)]];
                                       Var (Short «v19»); Var (Short «v18»); Var (Short «v11»);
                                       Con (SOME (Short «Bin»))
                                         [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                                          Var (Short «v6»)]]]))])])]);
                 (Pcon (SOME (Short «Bin»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Mat (Var (Short «v44»))
                    [(Pcon (SOME (Short «Tip»)) [],
                      Con (SOME (Short «Bin»))
                        [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v41»); Var (Short «v42»);
                         Con (SOME (Short «Bin»))
                           [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                            Var (Short «v36»)]; Con (SOME (Short «Tip»)) []]);
                     (Pcon (SOME (Short «Bin»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                      If
                        (App (Test (Compare Gt) IntT)
                           [Var (Short «v35»);
                            App (Arith Mul IntT) [Var (Short «balanced_map_delta»); Var (Short «v40»)]])
                        (Mat (Var (Short «v32»))
                           [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                            (Pcon (SOME (Short «Bin»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                             Mat (Var (Short «v31»))
                               [(Pcon (SOME (Short «Tip»)) [],Con (SOME (Short «Tip»)) []);
                                (Pcon (SOME (Short «Bin»)) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                                 If
                                   (App (Test (Compare Lt) IntT)
                                      [Var (Short «v30»);
                                       App (Arith Mul IntT) [Var (Short «balanced_map_ratio»); Var (Short «v25»)]])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v34»); Var (Short «v33»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)];
                                             Var (Short «v30»)]; Var (Short «v41»); Var (Short «v42»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                             Var (Short «v36»)]; Var (Short «v32»)]; Var (Short «v31»)])
                                   (Con (SOME (Short «Bin»))
                                      [App (Arith Add IntT)
                                         [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                                       Var (Short «v29»); Var (Short «v28»);
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)];
                                             App Opapp [Var (Short «balanced_map_size»); Var (Short «v27»)]];
                                          Var (Short «v41»); Var (Short «v42»);
                                          Con (SOME (Short «Bin»))
                                            [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                                             Var (Short «v36»)]; Var (Short «v27»)];
                                       Con (SOME (Short «Bin»))
                                         [App (Arith Add IntT)
                                            [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v25»)];
                                             App Opapp [Var (Short «balanced_map_size»); Var (Short «v26»)]];
                                          Var (Short «v34»); Var (Short «v33»); Var (Short «v26»); Var (Short «v31»)]]))])])
                        (Con (SOME (Short «Bin»))
                           [App (Arith Add IntT)
                              [App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v40»)]; Var (Short «v35»)];
                            Var (Short «v41»); Var (Short «v42»);
                            Con (SOME (Short «Bin»))
                              [Var (Short «v40»); Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                               Var (Short «v36»)];
                            Con (SOME (Short «Bin»))
                              [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»);
                               Var (Short «v31»)]]))])])))) -/
def balanced_map_balancer_v : v :=
  Closure (merge_env from_wordProg_env_8 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Fun (implode (lit "v42"))
      (Fun (implode (lit "v43"))
        (Fun (implode (lit "v44"))
          (Mat (Ident («namespace».Short (implode (lit "v43"))))
            [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                Mat (Ident («namespace».Short (implode (lit "v44"))))
                  [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                      Con (some («namespace».Short (implode (lit "Bin"))))
                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                          Ident («namespace».Short (implode (lit "v42"))),
                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                          Con (some («namespace».Short (implode (lit "Tip")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Bin"))))
                        [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                          Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                      Mat (Ident («namespace».Short (implode (lit "v17"))))
                        [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                            Mat (Ident («namespace».Short (implode (lit "v16"))))
                              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v41"))),
                                      Ident («namespace».Short (implode (lit "v42"))),
                                      Con (some («namespace».Short (implode (lit "Tip")))) [],
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Ident («namespace».Short (implode (lit "v20"))),
                                          Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v18"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []]]),
                                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                                      Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 3)), Ident («namespace».Short (implode (lit "v19"))),
                                      Ident («namespace».Short (implode (lit "v18"))),
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                                          Ident («namespace».Short (implode (lit "v42"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []],
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v4"))),
                                          Ident («namespace».Short (implode (lit "v3"))),
                                          Ident («namespace».Short (implode (lit "v2"))),
                                          Ident («namespace».Short (implode (lit "v1")))]])]),
                          (Pcon (some («namespace».Short (implode (lit "Bin"))))
                              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                                Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            Mat (Ident («namespace».Short (implode (lit "v16"))))
                              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                  Con (some («namespace».Short (implode (lit "Bin"))))
                                    [Lit (IntLit (int_of_num 3)), Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13"))),
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v41"))),
                                          Ident («namespace».Short (implode (lit "v42"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []],
                                      Con (some («namespace».Short (implode (lit "Bin"))))
                                        [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v19"))),
                                          Ident («namespace».Short (implode (lit "v18"))),
                                          Con (some («namespace».Short (implode (lit "Tip")))) [],
                                          Con (some («namespace».Short (implode (lit "Tip")))) []]]),
                                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                                      Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  ast.If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "v15"))),
                                        App (Arith ast.Mul IntT)
                                          [Ident («namespace».Short (implode (lit "balanced_map_ratio"))),
                                            Ident («namespace».Short (implode (lit "v10")))]])
                                    (Con (some («namespace».Short (implode (lit "Bin"))))
                                      [App (Arith ast.Add IntT)
                                          [Lit (IntLit (int_of_num 1)),
                                            Ident («namespace».Short (implode (lit "v20")))],
                                        Ident («namespace».Short (implode (lit "v19"))),
                                        Ident («namespace».Short (implode (lit "v18"))),
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v41"))),
                                            Ident («namespace».Short (implode (lit "v42"))),
                                            Con (some («namespace».Short (implode (lit "Tip")))) [],
                                            Con (some («namespace».Short (implode (lit "Bin"))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Ident («namespace».Short (implode (lit "v14"))),
                                                Ident («namespace».Short (implode (lit "v13"))),
                                                Ident («namespace».Short (implode (lit "v12"))),
                                                Ident («namespace».Short (implode (lit "v11")))]],
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Ident («namespace».Short (implode (lit "v9"))),
                                            Ident («namespace».Short (implode (lit "v8"))),
                                            Ident («namespace».Short (implode (lit "v7"))),
                                            Ident («namespace».Short (implode (lit "v6")))]])
                                    (Con (some («namespace».Short (implode (lit "Bin"))))
                                      [App (Arith ast.Add IntT)
                                          [Lit (IntLit (int_of_num 1)),
                                            Ident («namespace».Short (implode (lit "v20")))],
                                        Ident («namespace».Short (implode (lit "v14"))),
                                        Ident («namespace».Short (implode (lit "v13"))),
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [Lit (IntLit (int_of_num 1)),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                    Ident («namespace».Short (implode (lit "v12")))]],
                                            Ident («namespace».Short (implode (lit "v41"))),
                                            Ident («namespace».Short (implode (lit "v42"))),
                                            Con (some («namespace».Short (implode (lit "Tip")))) [],
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Con (some («namespace».Short (implode (lit "Bin"))))
                                          [App (Arith ast.Add IntT)
                                              [App (Arith ast.Add IntT)
                                                  [Lit (IntLit (int_of_num 1)),
                                                    Ident («namespace».Short (implode (lit "v10")))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                    Ident («namespace».Short (implode (lit "v11")))]],
                                            Ident («namespace».Short (implode (lit "v19"))),
                                            Ident («namespace».Short (implode (lit "v18"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con (some («namespace».Short (implode (lit "Bin"))))
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v8"))),
                                                Ident («namespace».Short (implode (lit "v7"))),
                                                Ident («namespace».Short (implode (lit "v6")))]]]))])])]),
              (Pcon (some («namespace».Short (implode (lit "Bin"))))
                  [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                    Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Mat (Ident («namespace».Short (implode (lit "v44"))))
                  [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                      Con (some («namespace».Short (implode (lit "Bin"))))
                        [App (Arith ast.Add IntT)
                            [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v40")))],
                          Ident («namespace».Short (implode (lit "v41"))),
                          Ident («namespace».Short (implode (lit "v42"))),
                          Con (some («namespace».Short (implode (lit "Bin"))))
                            [Ident («namespace».Short (implode (lit "v40"))),
                              Ident («namespace».Short (implode (lit "v39"))),
                              Ident («namespace».Short (implode (lit "v38"))),
                              Ident («namespace».Short (implode (lit "v37"))),
                              Ident («namespace».Short (implode (lit "v36")))],
                          Con (some («namespace».Short (implode (lit "Tip")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Bin"))))
                        [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                          Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                      ast.If
                        (App (Test (Compare Gt) IntT)
                          [Ident («namespace».Short (implode (lit "v35"))),
                            App (Arith ast.Mul IntT)
                              [Ident («namespace».Short (implode (lit "balanced_map_delta"))),
                                Ident («namespace».Short (implode (lit "v40")))]])
                        (Mat (Ident («namespace».Short (implode (lit "v32"))))
                          [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                              Con (some («namespace».Short (implode (lit "Tip")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                                  Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                              Mat (Ident («namespace».Short (implode (lit "v31"))))
                                [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                                    Con (some («namespace».Short (implode (lit "Tip")))) []),
                                  (Pcon (some («namespace».Short (implode (lit "Bin"))))
                                      [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                                        Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                                        Pvar (implode (lit "v21"))],
                                    ast.If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "v30"))),
                                          App (Arith ast.Mul IntT)
                                            [Ident («namespace».Short (implode (lit "balanced_map_ratio"))),
                                              Ident («namespace».Short (implode (lit "v25")))]])
                                      (Con (some («namespace».Short (implode (lit "Bin"))))
                                        [App (Arith ast.Add IntT)
                                            [App (Arith ast.Add IntT)
                                                [Lit (IntLit (int_of_num 1)),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v34"))),
                                          Ident («namespace».Short (implode (lit "v33"))),
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v40")))],
                                                  Ident («namespace».Short (implode (lit "v30")))],
                                              Ident («namespace».Short (implode (lit "v41"))),
                                              Ident («namespace».Short (implode (lit "v42"))),
                                              Con (some («namespace».Short (implode (lit "Bin"))))
                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                  Ident («namespace».Short (implode (lit "v39"))),
                                                  Ident («namespace».Short (implode (lit "v38"))),
                                                  Ident («namespace».Short (implode (lit "v37"))),
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Ident («namespace».Short (implode (lit "v32")))],
                                          Ident («namespace».Short (implode (lit "v31")))])
                                      (Con (some («namespace».Short (implode (lit "Bin"))))
                                        [App (Arith ast.Add IntT)
                                            [App (Arith ast.Add IntT)
                                                [Lit (IntLit (int_of_num 1)),
                                                  Ident («namespace».Short (implode (lit "v40")))],
                                              Ident («namespace».Short (implode (lit "v35")))],
                                          Ident («namespace».Short (implode (lit "v29"))),
                                          Ident («namespace».Short (implode (lit "v28"))),
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v40")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                      Ident («namespace».Short (implode (lit "v27")))]],
                                              Ident («namespace».Short (implode (lit "v41"))),
                                              Ident («namespace».Short (implode (lit "v42"))),
                                              Con (some («namespace».Short (implode (lit "Bin"))))
                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                  Ident («namespace».Short (implode (lit "v39"))),
                                                  Ident («namespace».Short (implode (lit "v38"))),
                                                  Ident («namespace».Short (implode (lit "v37"))),
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Ident («namespace».Short (implode (lit "v27")))],
                                          Con (some («namespace».Short (implode (lit "Bin"))))
                                            [App (Arith ast.Add IntT)
                                                [App (Arith ast.Add IntT)
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v25")))],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "balanced_map_size"))),
                                                      Ident («namespace».Short (implode (lit "v26")))]],
                                              Ident («namespace».Short (implode (lit "v34"))),
                                              Ident («namespace».Short (implode (lit "v33"))),
                                              Ident («namespace».Short (implode (lit "v26"))),
                                              Ident («namespace».Short (implode (lit "v31")))]]))])])
                        (Con (some («namespace».Short (implode (lit "Bin"))))
                          [App (Arith ast.Add IntT)
                              [App (Arith ast.Add IntT)
                                  [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v40")))],
                                Ident («namespace».Short (implode (lit "v35")))],
                            Ident («namespace».Short (implode (lit "v41"))),
                            Ident («namespace».Short (implode (lit "v42"))),
                            Con (some («namespace».Short (implode (lit "Bin"))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Ident («namespace».Short (implode (lit "v39"))),
                                Ident («namespace».Short (implode (lit "v38"))),
                                Ident («namespace».Short (implode (lit "v37"))),
                                Ident («namespace».Short (implode (lit "v36")))],
                            Con (some («namespace».Short (implode (lit "Bin"))))
                              [Ident («namespace».Short (implode (lit "v35"))),
                                Ident («namespace».Short (implode (lit "v34"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32"))),
                                Ident («namespace».Short (implode (lit "v31")))]]))])]))))

/- HOL4: from_wordProg_env_9 = write «balanced_map_balancer» balanced_map_balancer_v from_wordProg_env_8 -/
def from_wordProg_env_9 : sem_env v :=
  write (implode (lit "balanced_map_balancer")) balanced_map_balancer_v from_wordProg_env_8

/- HOL4: balanced_map_insert_v =
  Recclosure (merge_env from_wordProg_env_9 (merge_env reg_allocProg_env_149 init_env))
    [(«balanced_map_insert»,«v6»,
      Fun «v7»
        (Fun «v9»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «Tip»)) [],
                   App Opapp [App Opapp [Var (Short «balanced_map_singleton»); Var (Short «v7»)]; Var (Short «v9»)]);
                  (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                   Mat (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v4»)])
                     [(Pcon (SOME (Short «Less»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «balanced_map_balancel»); Var (Short «v4»)]; Var (Short «v3»)];
                             App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «balanced_map_insert»); Var (Short «v6»)]; Var (Short «v7»)];
                                   Var (Short «v9»)]; Var (Short «v2»)]]; Var (Short «v1»)]);
                      (Pcon (SOME (Short «Equal»)) [],
                       Con (SOME (Short «Bin»))
                         [Var (Short «v5»); Var (Short «v7»); Var (Short «v9»); Var (Short «v2»); Var (Short «v1»)]);
                      (Pcon (SOME (Short «Greater»)) [],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «balanced_map_balancer»); Var (Short «v4»)]; Var (Short «v3»)];
                             Var (Short «v2»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «balanced_map_insert»); Var (Short «v6»)]; Var (Short «v7»)];
                                Var (Short «v9»)]; Var (Short «v1»)]])])]))))] «balanced_map_insert» -/
def balanced_map_insert_v : v :=
  Recclosure (merge_env from_wordProg_env_9 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "balanced_map_insert"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v8"))
              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "balanced_map_singleton"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v9")))]),
                  (Pcon (some («namespace».Short (implode (lit "Bin"))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                        Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "v6"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v4")))])
                      [(Pcon (some («namespace».Short (implode (lit "Less")))) [],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "balanced_map_balancel"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "balanced_map_insert"))),
                                                  Ident («namespace».Short (implode (lit "v6")))],
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v9")))],
                                      Ident («namespace».Short (implode (lit "v2")))]],
                              Ident («namespace».Short (implode (lit "v1")))]),
                        (Pcon (some («namespace».Short (implode (lit "Equal")))) [],
                          Con (some («namespace».Short (implode (lit "Bin"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v7"))),
                              Ident («namespace».Short (implode (lit "v9"))),
                              Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]),
                        (Pcon (some («namespace».Short (implode (lit "Greater")))) [],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "balanced_map_balancer"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "balanced_map_insert"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  Ident («namespace».Short (implode (lit "v1")))]])])]))))]
    (implode (lit "balanced_map_insert"))

/- HOL4: from_wordProg_env_10 = write «balanced_map_insert» balanced_map_insert_v from_wordProg_env_9 -/
def from_wordProg_env_10 : sem_env v :=
  write (implode (lit "balanced_map_insert")) balanced_map_insert_v from_wordProg_env_9

/- HOL4: word_cse_bm_inter_eq_acc_v =
  Recclosure (merge_env from_wordProg_env_10 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_bm_inter_eq_acc»,«v7»,
      Fun «v8»
        (Fun «v6»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Tip»)) [],Var (Short «v6»));
               (Pcon (SOME (Short «Bin»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «word_cse_bm_inter_eq_acc»); Var (Short «v7»)]; Var (Short «v2»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «word_cse_bm_inter_eq_acc»); Var (Short «v7»)]; Var (Short «v1»)];
                      If
                        (App Equality
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «word_cse_listcmp»)];
                                  Var (Short «v4»)]; Var (Short «v7»)]; Con (SOME (Short «Some»)) [Var (Short «v3»)]])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «balanced_map_insert»); Var (Short «word_cse_listcmp»)];
                                  Var (Short «v4»)]; Var (Short «v3»)]; Var (Short «v6»)]) (Var (Short «v6»))]])])))]
    «word_cse_bm_inter_eq_acc» -/
def word_cse_bm_inter_eq_acc_v : v :=
  Recclosure (merge_env from_wordProg_env_10 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_bm_inter_eq_acc"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v6"))
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "Tip")))) [],
                  Ident («namespace».Short (implode (lit "v6")))),
                (Pcon (some («namespace».Short (implode (lit "Bin"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                      Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_cse_bm_inter_eq_acc"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_bm_inter_eq_acc"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          ast.If
                            (App Equality
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                                            Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v3")))]])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "balanced_map_insert"))),
                                            Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v6")))])
                            (Ident («namespace».Short (implode (lit "v6"))))]])])))]
    (implode (lit "word_cse_bm_inter_eq_acc"))

/- HOL4: from_wordProg_env_11 = write «word_cse_bm_inter_eq_acc» word_cse_bm_inter_eq_acc_v from_wordProg_env_10 -/
def from_wordProg_env_11 : sem_env v :=
  write (implode (lit "word_cse_bm_inter_eq_acc")) word_cse_bm_inter_eq_acc_v from_wordProg_env_10

/- HOL4: BALANCED_MAP_TYPE (LIST_TYPE NUM) UNIT_TYPE empty balanced_map_empty_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_wordProg_env_11 (merge_env reg_allocProg_env_149 init_env))
      (Con (SOME (Short «Tip»)) []) (build_state (refs ++ refs') po') balanced_map_empty_v ∧
    (no_change_refs (Con (SOME (Short «Tip»)) []) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def balanced_map_empty_v : v := (HOL.Aux.specPick fun x => BALANCED_MAP_TYPE (LIST_TYPE NUM) UNIT_TYPE empty x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_11 (merge_env reg_allocProg_env_149 init_env))
          (Con (some («namespace».Short (implode (lit "Tip")))) []) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Con (some («namespace».Short (implode (lit "Tip")))) []) → refs' = [])).val

/- HOL4: from_wordProg_env_12 = write «balanced_map_empty» balanced_map_empty_v from_wordProg_env_11 -/
def from_wordProg_env_12 : sem_env v :=
  write (implode (lit "balanced_map_empty")) balanced_map_empty_v from_wordProg_env_11

/- HOL4: word_cse_bm_inter_eq_v =
  Closure (merge_env from_wordProg_env_12 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp [App Opapp [Var (Short «word_cse_bm_inter_eq_acc»); Var (Short «v2»)]; Var (Short «v1»)];
           Var (Short «balanced_map_empty»)])) -/
def word_cse_bm_inter_eq_v : v :=
  Closure (merge_env from_wordProg_env_12 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_bm_inter_eq_acc"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))],
          Ident («namespace».Short (implode (lit "balanced_map_empty")))]))

/- HOL4: from_wordProg_env_13 = write «word_cse_bm_inter_eq» word_cse_bm_inter_eq_v from_wordProg_env_12 -/
def from_wordProg_env_13 : sem_env v :=
  write (implode (lit "word_cse_bm_inter_eq")) word_cse_bm_inter_eq_v from_wordProg_env_12

/- HOL4: from_wordProg_env_14 =
  write_cons «Recordtypeknowledge» (5,TypeStamp «Recordtypeknowledge» 147 0) from_wordProg_env_13 -/
def from_wordProg_env_14 : sem_env v :=
  write_cons (implode (lit "Recordtypeknowledge")) (5, TypeStamp (implode (lit "Recordtypeknowledge")) 147 0)
    from_wordProg_env_13

/- HOL4: word_cse_recordtypeknowledgeseldefto_canonical_v =
  Closure (merge_env from_wordProg_env_14 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v5»))]) -/
def word_cse_recordtypeknowledgeseldefto_canonical_v : v :=
  Closure (merge_env from_wordProg_env_14 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: from_wordProg_env_15 =
  write «word_cse_recordtypeknowledgeseldefto_canonical» word_cse_recordtypeknowledgeseldefto_canonical_v
    from_wordProg_env_14 -/
def from_wordProg_env_15 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))
    word_cse_recordtypeknowledgeseldefto_canonical_v from_wordProg_env_14

/- HOL4: word_cse_recordtypeknowledgeseldefto_latest_v =
  Closure (merge_env from_wordProg_env_15 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v4»))]) -/
def word_cse_recordtypeknowledgeseldefto_latest_v : v :=
  Closure (merge_env from_wordProg_env_15 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_wordProg_env_16 =
  write «word_cse_recordtypeknowledgeseldefto_latest» word_cse_recordtypeknowledgeseldefto_latest_v
    from_wordProg_env_15 -/
def from_wordProg_env_16 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefto_latest")) word_cse_recordtypeknowledgeseldefto_latest_v
    from_wordProg_env_15

/- HOL4: word_cse_recordtypeknowledgeseldefgets_mem_v =
  Closure (merge_env from_wordProg_env_16 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v3»))]) -/
def word_cse_recordtypeknowledgeseldefgets_mem_v : v :=
  Closure (merge_env from_wordProg_env_16 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_wordProg_env_17 =
  write «word_cse_recordtypeknowledgeseldefgets_mem» word_cse_recordtypeknowledgeseldefgets_mem_v
    from_wordProg_env_16 -/
def from_wordProg_env_17 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem")) word_cse_recordtypeknowledgeseldefgets_mem_v
    from_wordProg_env_16

/- HOL4: word_cse_recordtypeknowledgeseldefinstrs_mem_v =
  Closure (merge_env from_wordProg_env_17 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v2»))]) -/
def word_cse_recordtypeknowledgeseldefinstrs_mem_v : v :=
  Closure (merge_env from_wordProg_env_17 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_wordProg_env_18 =
  write «word_cse_recordtypeknowledgeseldefinstrs_mem» word_cse_recordtypeknowledgeseldefinstrs_mem_v
    from_wordProg_env_17 -/
def from_wordProg_env_18 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem")) word_cse_recordtypeknowledgeseldefinstrs_mem_v
    from_wordProg_env_17

/- HOL4: word_cse_recordtypeknowledgeseldefloads_mem_v =
  Closure (merge_env from_wordProg_env_18 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Var (Short «v1»))]) -/
def word_cse_recordtypeknowledgeseldefloads_mem_v : v :=
  Closure (merge_env from_wordProg_env_18 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_wordProg_env_19 =
  write «word_cse_recordtypeknowledgeseldefloads_mem» word_cse_recordtypeknowledgeseldefloads_mem_v
    from_wordProg_env_18 -/
def from_wordProg_env_19 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem")) word_cse_recordtypeknowledgeseldefloads_mem_v
    from_wordProg_env_18

/- HOL4: word_cse_recordtypeknowledgeseldefto_canonical_fupd_v =
  Closure (merge_env from_wordProg_env_19 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeknowledge»))
              [App Opapp [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def word_cse_recordtypeknowledgeseldefto_canonical_fupd_v : v :=
  Closure (merge_env from_wordProg_env_19 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_20 =
  write «word_cse_recordtypeknowledgeseldefto_canonical_fupd» word_cse_recordtypeknowledgeseldefto_canonical_fupd_v
    from_wordProg_env_19 -/
def from_wordProg_env_20 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))
    word_cse_recordtypeknowledgeseldefto_canonical_fupd_v from_wordProg_env_19

/- HOL4: word_cse_recordtypeknowledgeseldefto_latest_fupd_v =
  Closure (merge_env from_wordProg_env_20 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeknowledge»))
              [Var (Short «v5»); App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def word_cse_recordtypeknowledgeseldefto_latest_fupd_v : v :=
  Closure (merge_env from_wordProg_env_20 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_21 =
  write «word_cse_recordtypeknowledgeseldefto_latest_fupd» word_cse_recordtypeknowledgeseldefto_latest_fupd_v
    from_wordProg_env_20 -/
def from_wordProg_env_21 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))
    word_cse_recordtypeknowledgeseldefto_latest_fupd_v from_wordProg_env_20

/- HOL4: word_cse_recordtypeknowledgeseldefgets_mem_fupd_v =
  Closure (merge_env from_wordProg_env_21 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeknowledge»))
              [Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def word_cse_recordtypeknowledgeseldefgets_mem_fupd_v : v :=
  Closure (merge_env from_wordProg_env_21 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_22 =
  write «word_cse_recordtypeknowledgeseldefgets_mem_fupd» word_cse_recordtypeknowledgeseldefgets_mem_fupd_v
    from_wordProg_env_21 -/
def from_wordProg_env_22 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem_fupd"))
    word_cse_recordtypeknowledgeseldefgets_mem_fupd_v from_wordProg_env_21

/- HOL4: word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v =
  Closure (merge_env from_wordProg_env_22 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeknowledge»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v6»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v : v :=
  Closure (merge_env from_wordProg_env_22 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_23 =
  write «word_cse_recordtypeknowledgeseldefinstrs_mem_fupd» word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v
    from_wordProg_env_22 -/
def from_wordProg_env_23 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem_fupd"))
    word_cse_recordtypeknowledgeseldefinstrs_mem_fupd_v from_wordProg_env_22

/- HOL4: word_cse_recordtypeknowledgeseldefloads_mem_fupd_v =
  Closure (merge_env from_wordProg_env_23 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypeknowledge»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeknowledge»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v6»); Var (Short «v1»)]])])) -/
def word_cse_recordtypeknowledgeseldefloads_mem_fupd_v : v :=
  Closure (merge_env from_wordProg_env_23 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_wordProg_env_24 =
  write «word_cse_recordtypeknowledgeseldefloads_mem_fupd» word_cse_recordtypeknowledgeseldefloads_mem_fupd_v
    from_wordProg_env_23 -/
def from_wordProg_env_24 : sem_env v :=
  write (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem_fupd"))
    word_cse_recordtypeknowledgeseldefloads_mem_fupd_v from_wordProg_env_23

/- HOL4: word_cse_merge_data_v =
  Closure (merge_env from_wordProg_env_24 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v5»
       (Con (SOME (Short «Recordtypeknowledge»))
          [App Opapp
             [App Opapp
                [Var (Short «sptree_inter_eq»);
                 App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v5»)]];
           Con (SOME (Short «Ln»)) [];
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «filter»));
                 Fun «v3»
                   (Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Equality
                          [App Opapp
                             [App Opapp
                                [Var (Long «Alist» (Short «lookup»));
                                 App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem»); Var (Short «v5»)]];
                              Var (Short «v2»)]; Con (SOME (Short «Some»)) [Var (Short «v1»)]])])];
              App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem»); Var (Short «v4»)]];
           App Opapp
             [App Opapp
                [Var (Short «word_cse_bm_inter_eq»);
                 App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»); Var (Short «v5»)]];
           App Opapp
             [App Opapp
                [Var (Short «word_cse_bm_inter_eq»);
                 App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem»); Var (Short «v5»)]]])) -/
def word_cse_merge_data_v : v :=
  Closure (merge_env from_wordProg_env_24 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                  Ident («namespace».Short (implode (lit "v5")))]],
          Con (some («namespace».Short (implode (lit "Ln")))) [],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                  Fun (implode (lit "v3"))
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App Equality
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Alist"))
                                          («namespace».Short (implode (lit "lookup")))),
                                      App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem"))),
                                          Ident («namespace».Short (implode (lit "v5")))]],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Ident («namespace».Short (implode (lit "v1")))]])])],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem"))),
                  Ident («namespace».Short (implode (lit "v4")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_bm_inter_eq"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                  Ident («namespace».Short (implode (lit "v5")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_bm_inter_eq"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem"))),
                  Ident («namespace».Short (implode (lit "v5")))]]]))

/- HOL4: from_wordProg_env_25 = write «word_cse_merge_data» word_cse_merge_data_v from_wordProg_env_24 -/
def from_wordProg_env_25 : sem_env v :=
  write (implode (lit "word_cse_merge_data")) word_cse_merge_data_v from_wordProg_env_24

/- HOL4: word_cse_inttonum_v =
  Closure (merge_env from_wordProg_env_25 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)])
       (Let (SOME «k»)
          (App (Arith Sub IntT)
             [App (Arith Mul IntT) [Lit (IntLit 2); App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]];
              Lit (IntLit 1)])
          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))
       (App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)])) -/
def word_cse_inttonum_v : v :=
  Closure (merge_env from_wordProg_env_25 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (ast.If (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
      (Let (some (implode (lit "k")))
        (App (Arith ast.Sub IntT)
          [App (Arith ast.Mul IntT)
              [Lit (IntLit (int_of_num 2)),
                App (Arith ast.Sub IntT) [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v1")))]],
            Lit (IntLit (int_of_num 1))])
        (ast.If
          (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
      (App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))]))

/- HOL4: from_wordProg_env_26 = write «word_cse_inttonum» word_cse_inttonum_v from_wordProg_env_25 -/
def from_wordProg_env_26 : sem_env v :=
  write (implode (lit "word_cse_inttonum")) word_cse_inttonum_v from_wordProg_env_25

/- HOL4: word_cse_keep_data_v =
  Closure (merge_env from_wordProg_env_26 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «option_is_none»);
           App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v1»)]])) -/
def word_cse_keep_data_v : v :=
  Closure (merge_env from_wordProg_env_26 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "option_is_none"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: from_wordProg_env_27 = write «word_cse_keep_data» word_cse_keep_data_v from_wordProg_env_26 -/
def from_wordProg_env_27 : sem_env v :=
  write (implode (lit "word_cse_keep_data")) word_cse_keep_data_v from_wordProg_env_26

/- HOL4: ∀x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    WORD_CSE_KNOWLEDGE_TYPE (knowledge x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Recordtypeknowledge» 147 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧
      SPTREE_SPT_TYPE NUM x_5_x1_1_ v1_1 ∧ SPTREE_SPT_TYPE NUM x_4_x1_2_ v1_2 ∧
      LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) x_3_x1_3_ v1_3 ∧
      BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM x_2_x1_4_ v1_4 ∧ BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM x_1_x1_5_ v1_5 -/
def WORD_CSE_KNOWLEDGE_TYPE : word_cse.knowledge → semanticPrimitives.v → Prop
  | .mk x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeknowledge")) 147 0)) [v1_1, v1_2, v1_3, v1_4, v1_5] ∧
        SPTREE_SPT_TYPE NUM x_5_x1_1_ v1_1 ∧
        SPTREE_SPT_TYPE NUM x_4_x1_2_ v1_2 ∧
        LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) x_3_x1_3_ v1_3 ∧
        BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM x_2_x1_4_ v1_4 ∧
        BALANCED_MAP_TYPE (LIST_TYPE NUM) NUM x_1_x1_5_ v1_5


/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_cse_empty_data_v : v := (HOL.Aux.specPick fun x => WORD_CSE_KNOWLEDGE_TYPE empty_data x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_27 (merge_env reg_allocProg_env_149 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
            [Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) [],
              Ident («namespace».Short (implode (lit "balanced_map_empty"))),
              Ident («namespace».Short (implode (lit "balanced_map_empty")))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Recordtypeknowledge"))))
              [Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) [],
                Ident («namespace».Short (implode (lit "balanced_map_empty"))),
                Ident («namespace».Short (implode (lit "balanced_map_empty")))]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_28 = write «word_cse_empty_data» word_cse_empty_data_v from_wordProg_env_27 -/
def from_wordProg_env_28 : sem_env v :=
  write (implode (lit "word_cse_empty_data")) word_cse_empty_data_v from_wordProg_env_27

/- HOL4: word_cse_invalidate_data_v =
  Closure (merge_env from_wordProg_env_28 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If
          (App Opapp
             [App Opapp
                [Var (Short «word_cse_keep_data»);
                 App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v1»)]];
              Var (Short «v2»)]) (Var (Short «v1»)) (Var (Short «word_cse_empty_data»)))) -/
def word_cse_invalidate_data_v : v :=
  Closure (merge_env from_wordProg_env_28 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_cse_keep_data"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                    Ident («namespace».Short (implode (lit "v1")))]],
            Ident («namespace».Short (implode (lit "v2")))])
        (Ident («namespace».Short (implode (lit "v1"))))
        (Ident («namespace».Short (implode (lit "word_cse_empty_data"))))))

/- HOL4: from_wordProg_env_29 = write «word_cse_invalidate_data» word_cse_invalidate_data_v from_wordProg_env_28 -/
def from_wordProg_env_29 : sem_env v :=
  write (implode (lit "word_cse_invalidate_data")) word_cse_invalidate_data_v from_wordProg_env_28

/- HOL4: word_cse_arithoptonum_v =
  Closure (merge_env from_wordProg_env_29 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Add»)) [],Lit (IntLit 35)); (Pcon (SOME (Short «Sub»)) [],Lit (IntLit 36));
        (Pcon (SOME (Short «And»)) [],Lit (IntLit 37)); (Pcon (SOME (Short «Or»)) [],Lit (IntLit 38));
        (Pcon (SOME (Short «Xor»)) [],Lit (IntLit 39))]) -/
def word_cse_arithoptonum_v : v :=
  Closure (merge_env from_wordProg_env_29 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Add")))) [], Lit (IntLit (int_of_num 35))),
        (Pcon (some («namespace».Short (implode (lit "Sub")))) [], Lit (IntLit (int_of_num 36))),
        (Pcon (some («namespace».Short (implode (lit "And")))) [], Lit (IntLit (int_of_num 37))),
        (Pcon (some («namespace».Short (implode (lit "Or")))) [], Lit (IntLit (int_of_num 38))),
        (Pcon (some («namespace».Short (implode (lit "Xor")))) [], Lit (IntLit (int_of_num 39)))])

/- HOL4: from_wordProg_env_30 = write «word_cse_arithoptonum» word_cse_arithoptonum_v from_wordProg_env_29 -/
def from_wordProg_env_30 : sem_env v :=
  write (implode (lit "word_cse_arithoptonum")) word_cse_arithoptonum_v from_wordProg_env_29

/- HOL4: word_cse_regimmtonumlist_v =
  Closure (merge_env from_wordProg_env_30 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
         Con (SOME (Short «::»))
           [Lit (IntLit 33);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],
         Con (SOME (Short «::»))
           [Lit (IntLit 34);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_cse_inttonum»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]])]) -/
def word_cse_regimmtonumlist_v : v :=
  Closure (merge_env from_wordProg_env_30 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 33)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 34)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_inttonum"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_wordProg_env_31 = write «word_cse_regimmtonumlist» word_cse_regimmtonumlist_v from_wordProg_env_30 -/
def from_wordProg_env_31 : sem_env v :=
  write (implode (lit "word_cse_regimmtonumlist")) word_cse_regimmtonumlist_v from_wordProg_env_30

/- HOL4: word_cse_shifttonum_v =
  Closure (merge_env from_wordProg_env_31 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],Lit (IntLit 40));
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],Lit (IntLit 41));
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],Lit (IntLit 42));
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Lit (IntLit 43))]) -/
def word_cse_shifttonum_v : v :=
  Closure (merge_env from_wordProg_env_31 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Lit (IntLit (int_of_num 40))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Lit (IntLit (int_of_num 41))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Lit (IntLit (int_of_num 42))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Lit (IntLit (int_of_num 43)))])

/- HOL4: from_wordProg_env_32 = write «word_cse_shifttonum» word_cse_shifttonum_v from_wordProg_env_31 -/
def from_wordProg_env_32 : sem_env v :=
  write (implode (lit "word_cse_shifttonum")) word_cse_shifttonum_v from_wordProg_env_31

/- HOL4: word_cse_arithtonumlist_v =
  Closure (merge_env from_wordProg_env_32 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Mat (Var (Short «v41»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         App ListAppend
           [Con (SOME (Short «::»))
              [Lit (IntLit 25);
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «word_cse_arithoptonum»); Var (Short «v4»)];
                  Con (SOME (Short «::»))
                    [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]];
            App Opapp [Var (Short «word_cse_regimmtonumlist»); Var (Short «v1»)]]);
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
         App ListAppend
           [Con (SOME (Short «::»))
              [Lit (IntLit 28);
               Con (SOME (Short «::»))
                 [App Opapp [Var (Short «word_cse_shifttonum»); Var (Short «v8»)];
                  Con (SOME (Short «::»))
                    [App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]];
            App Opapp [Var (Short «word_cse_regimmtonumlist»); Var (Short «v5»)]]);
        (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
         Con (SOME (Short «::»))
           [Lit (IntLit 29);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v10»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v9»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
         Con (SOME (Short «::»))
           [Lit (IntLit 26);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v13»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v12»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         Con (SOME (Short «::»))
           [Lit (IntLit 27);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v17»); Lit (IntLit 100)];
                  Con (SOME (Short «::»))
                    [App (Arith Add IntT) [Var (Short «v16»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
         Con (SOME (Short «::»))
           [Lit (IntLit 30);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v23»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v22»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Con (SOME (Short «::»))
           [Lit (IntLit 31);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v27»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
         Con (SOME (Short «::»))
           [Lit (IntLit 32);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v31»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v30»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Con (SOME (Short «::»))
           [Lit (IntLit 48);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v35»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v34»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
         Con (SOME (Short «::»))
           [Lit (IntLit 49);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v38»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v37»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]])]) -/
def word_cse_arithtonumlist_v : v :=
  Closure (merge_env from_wordProg_env_32 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Mat (Ident («namespace».Short (implode (lit "v41"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          App ListAppend
            [Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 25)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_arithoptonum"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 100))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_regimmtonumlist"))),
                  Ident («namespace».Short (implode (lit "v1")))]]),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5"))],
          App ListAppend
            [Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 28)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_shifttonum"))),
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 100))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_regimmtonumlist"))),
                  Ident («namespace».Short (implode (lit "v5")))]]),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 29)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
              Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 26)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v13"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
              Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 27)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v18"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v17"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 100))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 30)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v23"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 31)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v26"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 32)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v31"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v30"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 48)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v35"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v34"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 49)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v38"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v37"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])])

/- HOL4: from_wordProg_env_33 = write «word_cse_arithtonumlist» word_cse_arithtonumlist_v from_wordProg_env_32 -/
def from_wordProg_env_33 : sem_env v :=
  write (implode (lit "word_cse_arithtonumlist")) word_cse_arithtonumlist_v from_wordProg_env_32

/- HOL4: word_cse_fptonumlist_v =
  Closure (merge_env from_wordProg_env_33 (merge_env reg_allocProg_env_149 init_env)) «v43»
    (Mat (Var (Short «v43»))
       [(Pcon (SOME (Short «Fpless»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «::»))
           [Lit (IntLit 5);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fplessequal»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         Con (SOME (Short «::»))
           [Lit (IntLit 6);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpequal»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
         Con (SOME (Short «::»))
           [Lit (IntLit 7);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v8»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpabs»)) [Pvar «v11»; Pvar «v10»],
         Con (SOME (Short «::»))
           [Lit (IntLit 8);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v10»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpneg»)) [Pvar «v13»; Pvar «v12»],
         Con (SOME (Short «::»))
           [Lit (IntLit 9);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v12»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v15»; Pvar «v14»],
         Con (SOME (Short «::»))
           [Lit (IntLit 10);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v14»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpadd»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
         Con (SOME (Short «::»))
           [Lit (IntLit 11);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v17»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v16»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpsub»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
         Con (SOME (Short «::»))
           [Lit (IntLit 12);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v20»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v19»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpmul»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
         Con (SOME (Short «::»))
           [Lit (IntLit 13);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v23»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v22»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpdiv»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Con (SOME (Short «::»))
           [Lit (IntLit 14);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v25»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpfma»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],
         Con (SOME (Short «::»))
           [Lit (IntLit 15);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v30»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v29»); Lit (IntLit 100)];
                  Con (SOME (Short «::»))
                    [App (Arith Add IntT) [Var (Short «v28»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]]);
        (Pcon (SOME (Short «Fpmov»)) [Pvar «v32»; Pvar «v31»],
         Con (SOME (Short «::»))
           [Lit (IntLit 16);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v31»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Con (SOME (Short «::»))
           [Lit (IntLit 17);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v34»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v33»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
         Con (SOME (Short «::»))
           [Lit (IntLit 18);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v37»); Lit (IntLit 100)];
               Con (SOME (Short «::»))
                 [App (Arith Add IntT) [Var (Short «v36»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Fptoint»)) [Pvar «v40»; Pvar «v39»],
         Con (SOME (Short «::»))
           [Lit (IntLit 19);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v39»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpfromint»)) [Pvar «v42»; Pvar «v41»],
         Con (SOME (Short «::»))
           [Lit (IntLit 20);
            Con (SOME (Short «::»))
              [App (Arith Add IntT) [Var (Short «v41»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]])]) -/
def word_cse_fptonumlist_v : v :=
  Closure (merge_env from_wordProg_env_33 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v43"))
    (Mat (Ident («namespace».Short (implode (lit "v43"))))
      [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 5)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 6)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 7)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v8"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 8)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 9)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 10)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v14"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 11)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v17"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v16"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 12)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v19"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 13)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v23"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 14)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v26"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v25"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 15)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v30"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v29"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v28"))), Lit (IntLit (int_of_num 100))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 16)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v31"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 17)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v34"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 18)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v37"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v36"))), Lit (IntLit (int_of_num 100))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 19)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v39"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 20)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v41"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_wordProg_env_34 = write «word_cse_fptonumlist» word_cse_fptonumlist_v from_wordProg_env_33 -/
def from_wordProg_env_34 : sem_env v :=
  write (implode (lit "word_cse_fptonumlist")) word_cse_fptonumlist_v from_wordProg_env_33

/- HOL4: word_cse_insttonumlist_v =
  Closure (merge_env from_wordProg_env_34 (merge_env reg_allocProg_env_149 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Skip»)) [],Con (SOME (Short «::»)) [Lit (IntLit 1); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «::»))
           [Lit (IntLit 2);
            Con (SOME (Short «::»))
              [App Opapp [Var (Short «word_cse_inttonum»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Arith»)) [Pvar «v3»],
         Con (SOME (Short «::»)) [Lit (IntLit 3); App Opapp [Var (Short «word_cse_arithtonumlist»); Var (Short «v3»)]]);
        (Pcon (SOME (Short «Mem»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         Con (SOME (Short «::»)) [Lit (IntLit 1); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Fp»)) [Pvar «v7»],
         Con (SOME (Short «::»)) [Lit (IntLit 4); App Opapp [Var (Short «word_cse_fptonumlist»); Var (Short «v7»)]])]) -/
def word_cse_insttonumlist_v : v :=
  Closure (merge_env from_wordProg_env_34 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 1)), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Const_1"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_inttonum"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 3)),
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_arithtonumlist"))),
                  Ident («namespace».Short (implode (lit "v3")))]]),
        (Pcon (some («namespace».Short (implode (lit "Mem"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 1)), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (IntLit (int_of_num 4)),
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_fptonumlist"))),
                  Ident («namespace».Short (implode (lit "v7")))]])])

/- HOL4: from_wordProg_env_35 = write «word_cse_insttonumlist» word_cse_insttonumlist_v from_wordProg_env_34 -/
def from_wordProg_env_35 : sem_env v :=
  write (implode (lit "word_cse_insttonumlist")) word_cse_insttonumlist_v from_wordProg_env_34

/- HOL4: word_cse_add_to_data_const_v =
  Closure (merge_env from_wordProg_env_35 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Let (SOME «v2»)
             (App Opapp
                [Var (Short «word_cse_insttonumlist»);
                 Con (SOME (Short «Const_1»)) [Var (Short «v4»); Var (Short «v5»)]])
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «word_cse_listcmp»)]; Var (Short «v2»)];
                    App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»); Var (Short «v3»)]])
                [(Pcon (SOME (Short «None»)) [],
                  Con NONE
                    [App Opapp
                       [App Opapp
                          [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                           App Opapp
                             [Var (Short «const»);
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)]; Var (Short «v4»)];
                                 App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v3»)]]]];
                        App Opapp
                          [App Opapp
                             [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                              App Opapp
                                [Var (Short «const»);
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)]; Var (Short «v4»)];
                                    App Opapp
                                      [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]]]];
                           App Opapp
                             [App Opapp
                                [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem_fupd»);
                                 App Opapp
                                   [Var (Short «const»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «balanced_map_insert»); Var (Short «word_cse_listcmp»)];
                                             Var (Short «v2»)]; Var (Short «v4»)];
                                       App Opapp
                                         [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»); Var (Short «v3»)]]]];
                              Var (Short «v3»)]]];
                     Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v4»); Var (Short «v5»)]]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con NONE
                    [App Opapp
                       [App Opapp
                          [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                           App Opapp
                             [Var (Short «const»);
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)]; Var (Short «v1»)];
                                 App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v3»)]]]];
                        App Opapp
                          [App Opapp
                             [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                              App Opapp
                                [Var (Short «const»);
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)]; Var (Short «v4»)];
                                    App Opapp
                                      [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]]]];
                           Var (Short «v3»)]];
                     Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v4»); Var (Short «v5»)]]])])))) -/
def word_cse_add_to_data_const_v : v :=
  Closure (merge_env from_wordProg_env_35 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Let (some (implode (lit "v2")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "word_cse_insttonumlist"))),
              Con (some («namespace».Short (implode (lit "Const_1"))))
                [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v5")))]])
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                        Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                    Ident («namespace».Short (implode (lit "v3")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con none
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                        Ident («namespace».Short (implode (lit "v3")))]]]],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                            Ident («namespace».Short (implode (lit "v3")))]]]],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Short
                                        (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem_fupd"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "balanced_map_insert"))),
                                                        Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                                                Ident («namespace».Short (implode (lit "v3")))]]]],
                                Ident («namespace».Short (implode (lit "v3")))]]],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Const_1"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v5")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con none
                  [App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                        Ident («namespace».Short (implode (lit "v3")))]]]],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                            Ident («namespace».Short (implode (lit "v3")))]]]],
                            Ident («namespace».Short (implode (lit "v3")))]],
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Const_1"))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v5")))]]])]))))

/- HOL4: from_wordProg_env_36 = write «word_cse_add_to_data_const» word_cse_add_to_data_const_v from_wordProg_env_35 -/
def from_wordProg_env_36 : sem_env v :=
  write (implode (lit "word_cse_add_to_data_const")) word_cse_add_to_data_const_v from_wordProg_env_35

/- HOL4: word_cse_firstregofarith_v =
  Closure (merge_env from_wordProg_env_36 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Mat (Var (Short «v41»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»));
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],Var (Short «v7»));
        (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],Var (Short «v11»));
        (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],Var (Short «v15»));
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],Var (Short «v20»));
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],Var (Short «v24»));
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],Var (Short «v28»));
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],Var (Short «v32»));
        (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],Var (Short «v36»));
        (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],Var (Short «v40»))]) -/
def word_cse_firstregofarith_v : v :=
  Closure (merge_env from_wordProg_env_36 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Mat (Ident («namespace».Short (implode (lit "v41"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3")))),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5"))],
          Ident («namespace».Short (implode (lit "v7")))),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Ident («namespace».Short (implode (lit "v11")))),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
              Pvar (implode (lit "v12"))],
          Ident («namespace».Short (implode (lit "v15")))),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
              Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Ident («namespace».Short (implode (lit "v20")))),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21"))],
          Ident («namespace».Short (implode (lit "v24")))),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          Ident («namespace».Short (implode (lit "v28")))),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          Ident («namespace».Short (implode (lit "v32")))),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          Ident («namespace».Short (implode (lit "v36")))),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          Ident («namespace».Short (implode (lit "v40"))))])

/- HOL4: from_wordProg_env_37 = write «word_cse_firstregofarith» word_cse_firstregofarith_v from_wordProg_env_36 -/
def from_wordProg_env_37 : sem_env v :=
  write (implode (lit "word_cse_firstregofarith")) word_cse_firstregofarith_v from_wordProg_env_36

/- HOL4: word_cse_invalidate_regs_v =
  Recclosure (merge_env from_wordProg_env_37 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_invalidate_regs»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «word_cse_invalidate_regs»);
                   App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «word_cse_invalidate_regs» -/
def word_cse_invalidate_regs_v : v :=
  Recclosure (merge_env from_wordProg_env_37 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_invalidate_regs"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_invalidate_regs"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "word_cse_invalidate_regs"))

/- HOL4: from_wordProg_env_38 = write «word_cse_invalidate_regs» word_cse_invalidate_regs_v from_wordProg_env_37 -/
def from_wordProg_env_38 : sem_env v :=
  write (implode (lit "word_cse_invalidate_regs")) word_cse_invalidate_regs_v from_wordProg_env_37

/- HOL4: word_cse_arithwrites_v =
  Closure (merge_env from_wordProg_env_38 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Mat (Var (Short «v41»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
         Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
         Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
         Con (SOME (Short «::»))
           [Var (Short «v15»); Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         Con (SOME (Short «::»))
           [Var (Short «v20»); Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
         Con (SOME (Short «::»))
           [Var (Short «v24»); Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Con (SOME (Short «::»))
           [Var (Short «v28»); Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
         Con (SOME (Short «::»))
           [Var (Short «v32»); Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Con (SOME (Short «::»))
           [Var (Short «v36»); Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
         Con (SOME (Short «::»))
           [Var (Short «v40»); Con (SOME (Short «::»)) [Var (Short «v39»); Con (SOME (Short «[]»)) []]])]) -/
def word_cse_arithwrites_v : v :=
  Closure (merge_env from_wordProg_env_38 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Mat (Ident («namespace».Short (implode (lit "v41"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
              Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v7"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v11"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
              Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v15"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v14"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
              Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v20"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v19"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v24"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v21"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v28"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v32"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v29"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v36"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v33"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v40"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v39"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_wordProg_env_39 = write «word_cse_arithwrites» word_cse_arithwrites_v from_wordProg_env_38 -/
def from_wordProg_env_39 : sem_env v :=
  write (implode (lit "word_cse_arithwrites")) word_cse_arithwrites_v from_wordProg_env_38

/- HOL4: word_cse_canonicalregs_v =
  Closure (merge_env from_wordProg_env_39 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v2»)];
              App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v1»)]];
           Var (Short «v2»)])) -/
def word_cse_canonicalregs_v : v :=
  Closure (merge_env from_wordProg_env_39 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_wordProg_env_40 = write «word_cse_canonicalregs» word_cse_canonicalregs_v from_wordProg_env_39 -/
def from_wordProg_env_40 : sem_env v :=
  write (implode (lit "word_cse_canonicalregs")) word_cse_canonicalregs_v from_wordProg_env_39

/- HOL4: word_cse_canonicalregs'_v =
  Closure (merge_env from_wordProg_env_40 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1»)
             (App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v3»)]; Var (Short «v4»)])
             (If (App (Test Equal IntT) [Var (Short «v1»); Var (Short «v2»)]) (Var (Short «v4»)) (Var (Short «v1»)))))) -/
def word_cse_canonicalregs'_v : v :=
  Closure (merge_env from_wordProg_env_40 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                  Ident («namespace».Short (implode (lit "v3")))],
              Ident («namespace».Short (implode (lit "v4")))])
          (ast.If
            (App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
            (Ident («namespace».Short (implode (lit "v4")))) (Ident («namespace».Short (implode (lit "v1"))))))))

/- HOL4: from_wordProg_env_41 = write «word_cse_canonicalregs'» word_cse_canonicalregs'_v from_wordProg_env_40 -/
def from_wordProg_env_41 : sem_env v :=
  write (implode (lit "word_cse_canonicalregs'")) word_cse_canonicalregs'_v from_wordProg_env_40

/- HOL4: word_cse_canonicalimmreg'_v =
  Closure (merge_env from_wordProg_env_41 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
               Con (SOME (Short «Reg_1»))
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v3»)]; Var (Short «v4»)];
                     Var (Short «v1»)]]);
              (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Con (SOME (Short «Imm_1»)) [Var (Short «v2»)])]))) -/
def word_cse_canonicalimmreg'_v : v :=
  Closure (merge_env from_wordProg_env_41 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Reg_1"))))
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Imm_1"))))
                [Ident («namespace».Short (implode (lit "v2")))])])))

/- HOL4: from_wordProg_env_42 = write «word_cse_canonicalimmreg'» word_cse_canonicalimmreg'_v from_wordProg_env_41 -/
def from_wordProg_env_42 : sem_env v :=
  write (implode (lit "word_cse_canonicalimmreg'")) word_cse_canonicalimmreg'_v from_wordProg_env_41

/- HOL4: word_cse_canonicalarith_v =
  Closure (merge_env from_wordProg_env_42 (merge_env reg_allocProg_env_149 init_env)) «v41»
    (Fun «v42»
       (Mat (Var (Short «v42»))
          [(Pcon (SOME (Short «Binop»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Binop»))
              [Var (Short «v4»); Var (Short «v3»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v3»)]; Var (Short «v41»)];
                  Var (Short «v2»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalimmreg'»); Var (Short «v3»)]; Var (Short «v41»)];
                  Var (Short «v1»)]]);
           (Pcon (SOME (Short «Shift_1»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
            Con (SOME (Short «Shift_1»))
              [Var (Short «v8»); Var (Short «v7»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v7»)]; Var (Short «v41»)];
                  Var (Short «v6»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalimmreg'»); Var (Short «v7»)]; Var (Short «v41»)];
                  Var (Short «v5»)]]);
           (Pcon (SOME (Short «Div_1»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
            Con (SOME (Short «Div_1»))
              [Var (Short «v11»);
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v10»)];
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v9»)]]);
           (Pcon (SOME (Short «Longmul»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
            Con (SOME (Short «Longmul»))
              [Var (Short «v15»); Var (Short «v14»);
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v13»)];
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v12»)]]);
           (Pcon (SOME (Short «Longdiv»)) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
            Con (SOME (Short «Longdiv»))
              [Var (Short «v20»); Var (Short «v19»);
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v18»)];
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v17»)];
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v16»)]]);
           (Pcon (SOME (Short «Addcarry»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
            Con (SOME (Short «Addcarry»))
              [Var (Short «v24»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v24»)]; Var (Short «v41»)];
                  Var (Short «v23»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v24»)]; Var (Short «v41»)];
                  Var (Short «v22»)]; Var (Short «v21»)]);
           (Pcon (SOME (Short «Addoverflow»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
            Con (SOME (Short «Addoverflow»))
              [Var (Short «v28»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v28»)]; Var (Short «v41»)];
                  Var (Short «v27»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v28»)]; Var (Short «v41»)];
                  Var (Short «v26»)]; Var (Short «v25»)]);
           (Pcon (SOME (Short «Suboverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
            Con (SOME (Short «Suboverflow»))
              [Var (Short «v32»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v32»)]; Var (Short «v41»)];
                  Var (Short «v31»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v32»)]; Var (Short «v41»)];
                  Var (Short «v30»)]; Var (Short «v29»)]);
           (Pcon (SOME (Short «Imul»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
            Con (SOME (Short «Imul»))
              [Var (Short «v36»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v36»)]; Var (Short «v41»)];
                  Var (Short «v35»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v36»)]; Var (Short «v41»)];
                  Var (Short «v34»)]; Var (Short «v33»)]);
           (Pcon (SOME (Short «Idiv»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
            Con (SOME (Short «Idiv»))
              [Var (Short «v40»); Var (Short «v39»);
               App Opapp [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v41»)]; Var (Short «v38»)];
               App Opapp
                 [App Opapp [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v39»)]; Var (Short «v41»)];
                  Var (Short «v37»)]])])) -/
def word_cse_canonicalarith_v : v :=
  Closure (merge_env from_wordProg_env_42 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v41"))
    (Fun (implode (lit "v42"))
      (Mat (Ident («namespace».Short (implode (lit "v42"))))
        [(Pcon (some («namespace».Short (implode (lit "Binop"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Binop"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalimmreg'"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                Pvar (implode (lit "v5"))],
            Con (some («namespace».Short (implode (lit "Shift_1"))))
              [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v6")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalimmreg'"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v5")))]]),
          (Pcon (some («namespace».Short (implode (lit "Div_1"))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
            Con (some («namespace».Short (implode (lit "Div_1"))))
              [Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v10")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v9")))]]),
          (Pcon (some («namespace».Short (implode (lit "Longmul"))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                Pvar (implode (lit "v12"))],
            Con (some («namespace».Short (implode (lit "Longmul"))))
              [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v13")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v12")))]]),
          (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
            Con (some («namespace».Short (implode (lit "Longdiv"))))
              [Ident («namespace».Short (implode (lit "v20"))), Ident («namespace».Short (implode (lit "v19"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v18")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v17")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v16")))]]),
          (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                Pvar (implode (lit "v21"))],
            Con (some («namespace».Short (implode (lit "Addcarry"))))
              [Ident («namespace».Short (implode (lit "v24"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v24")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v23")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v24")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v22")))],
                Ident («namespace».Short (implode (lit "v21")))]),
          (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                Pvar (implode (lit "v25"))],
            Con (some («namespace».Short (implode (lit "Addoverflow"))))
              [Ident («namespace».Short (implode (lit "v28"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v28")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v27")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v28")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v26")))],
                Ident («namespace».Short (implode (lit "v25")))]),
          (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                Pvar (implode (lit "v29"))],
            Con (some («namespace».Short (implode (lit "Suboverflow"))))
              [Ident («namespace».Short (implode (lit "v32"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v32")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v31")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v32")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v30")))],
                Ident («namespace».Short (implode (lit "v29")))]),
          (Pcon (some («namespace».Short (implode (lit "Imul"))))
              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                Pvar (implode (lit "v33"))],
            Con (some («namespace».Short (implode (lit "Imul"))))
              [Ident («namespace».Short (implode (lit "v36"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v36")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v35")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v36")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v34")))],
                Ident («namespace».Short (implode (lit "v33")))]),
          (Pcon (some («namespace».Short (implode (lit "Idiv"))))
              [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                Pvar (implode (lit "v37"))],
            Con (some («namespace».Short (implode (lit "Idiv"))))
              [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v39"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v38")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                            Ident («namespace».Short (implode (lit "v39")))],
                        Ident («namespace».Short (implode (lit "v41")))],
                    Ident («namespace».Short (implode (lit "v37")))]])]))

/- HOL4: from_wordProg_env_43 = write «word_cse_canonicalarith» word_cse_canonicalarith_v from_wordProg_env_42 -/
def from_wordProg_env_43 : sem_env v :=
  write (implode (lit "word_cse_canonicalarith")) word_cse_canonicalarith_v from_wordProg_env_42

/- HOL4: word_cse_arithreads_v =
  Closure (merge_env from_wordProg_env_43 (merge_env reg_allocProg_env_149 init_env)) «v45»
    (Mat (Var (Short «v45»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
             Con (SOME (Short «::»))
               [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],
             Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []])]);
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
         Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v7»],
             Con (SOME (Short «::»))
               [Var (Short «v10»); Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v8»],
             Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []])]);
        (Pcon (SOME (Short «Div_1»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
         Con (SOME (Short «::»))
           [Var (Short «v14»); Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Longmul»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         Con (SOME (Short «::»))
           [Var (Short «v17»); Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
         Con (SOME (Short «::»))
           [Var (Short «v22»);
            Con (SOME (Short «::»))
              [Var (Short «v21»); Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Con (SOME (Short «::»))
           [Var (Short «v27»);
            Con (SOME (Short «::»))
              [Var (Short «v26»); Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
         Con (SOME (Short «::»))
           [Var (Short «v31»); Con (SOME (Short «::»)) [Var (Short «v30»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Con (SOME (Short «::»))
           [Var (Short «v35»); Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Imul»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
         Con (SOME (Short «::»))
           [Var (Short «v39»); Con (SOME (Short «::»)) [Var (Short «v38»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Idiv»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»],
         Con (SOME (Short «::»))
           [Var (Short «v42»); Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]])]) -/
def word_cse_arithreads_v : v :=
  Closure (merge_env from_wordProg_env_43 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v45"))
    (Mat (Ident («namespace».Short (implode (lit "v45"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []])]),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9"))],
          Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v7"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v10"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v10"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []])]),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v14"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v13"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
              Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v17"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v16"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v22"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v21"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v27"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v26"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v25"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v31"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v30"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v35"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v34"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v39"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v38"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42")),
              Pvar (implode (lit "v41"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v42"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v41"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]])])

/- HOL4: from_wordProg_env_44 = write «word_cse_arithreads» word_cse_arithreads_v from_wordProg_env_43 -/
def from_wordProg_env_44 : sem_env v :=
  write (implode (lit "word_cse_arithreads")) word_cse_arithreads_v from_wordProg_env_43

/- HOL4: word_cse_can_mem_arith_v =
  Closure (merge_env from_wordProg_env_44 (merge_env reg_allocProg_env_149 init_env)) «v45»
    (Mat (Var (Short «v45»))
       [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
             Log Andalso (App Opapp [Var (Short «odd»); Var (Short «v4»)])
               (App Opapp [Var (Short «odd»); Var (Short «v1»)]));
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],App Opapp [Var (Short «odd»); Var (Short «v4»)])]);
        (Pcon (SOME (Short «Shift_1»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
         Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v7»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v8»],App Opapp [Var (Short «odd»); Var (Short «v10»)])]);
        (Pcon (SOME (Short «Div_1»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
         Log Andalso (App Opapp [Var (Short «odd»); Var (Short «v14»)])
           (App Opapp [Var (Short «odd»); Var (Short «v13»)]));
        (Pcon (SOME (Short «Longmul»)) [Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Longdiv»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»; Pvar «v20»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Addcarry»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Addoverflow»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Suboverflow»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Imul»)) [Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Idiv»)) [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_cse_can_mem_arith_v : v :=
  Closure (merge_env from_wordProg_env_44 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v45"))
    (Mat (Ident («namespace».Short (implode (lit "v45"))))
      [(Pcon (some («namespace».Short (implode (lit "Binop"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v4")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v4")))])]),
        (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9"))],
          Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v7"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v8"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v10")))])]),
        (Pcon (some («namespace».Short (implode (lit "Div_1"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Log Andalso
            (App Opapp
              [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v14")))])
            (App Opapp
              [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v13")))])),
        (Pcon (some («namespace».Short (implode (lit "Longmul"))))
            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
              Pvar (implode (lit "v16"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
              Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
              Pvar (implode (lit "v29"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
            [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
              Pvar (implode (lit "v33"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Imul"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
              Pvar (implode (lit "v37"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Idiv"))))
            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42")),
              Pvar (implode (lit "v41"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_45 = write «word_cse_can_mem_arith» word_cse_can_mem_arith_v from_wordProg_env_44 -/
def from_wordProg_env_45 : sem_env v :=
  write (implode (lit "word_cse_can_mem_arith")) word_cse_can_mem_arith_v from_wordProg_env_44

/- HOL4: word_cse_add_to_data_aux_v =
  Closure (merge_env from_wordProg_env_45 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v6»
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «word_cse_listcmp»)]; Var (Short «v4»)];
                    App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»); Var (Short «v3»)]])
                [(Pcon (SOME (Short «None»)) [],
                  If (App Opapp [Var (Short «even»); Var (Short «v5»)]) (Con NONE [Var (Short «v3»); Var (Short «v6»)])
                    (Con NONE
                       [App Opapp
                          [App Opapp
                             [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                              App Opapp
                                [Var (Short «const»);
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v5»)];
                                    App Opapp
                                      [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v3»)]]]];
                           App Opapp
                             [App Opapp
                                [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                 App Opapp
                                   [Var (Short «const»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v5»)];
                                       App Opapp
                                         [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]]]];
                              App Opapp
                                [App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem_fupd»);
                                    App Opapp
                                      [Var (Short «const»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «balanced_map_insert»); Var (Short «word_cse_listcmp»)];
                                                Var (Short «v4»)]; Var (Short «v5»)];
                                          App Opapp
                                            [Var (Short «word_cse_recordtypeknowledgeseldefinstrs_mem»);
                                             Var (Short «v3»)]]]]; Var (Short «v3»)]]]; Var (Short «v6»)]));
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v2»)];
                           App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]];
                        Var (Short «v2»)])
                    (If (App Opapp [Var (Short «even»); Var (Short «v5»)])
                       (Con NONE
                          [Var (Short «v3»);
                           Con (SOME (Short «Move»))
                             [Lit (IntLit 0);
                              Con (SOME (Short «::»))
                                [Con NONE [Var (Short «v5»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])
                       (Con NONE
                          [App Opapp
                             [App Opapp
                                [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                 App Opapp
                                   [Var (Short «const»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v2»)];
                                       App Opapp
                                         [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                          Var (Short «v3»)]]]];
                              App Opapp
                                [App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                    App Opapp
                                      [Var (Short «const»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)];
                                             Var (Short «v5»)];
                                          App Opapp
                                            [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                             Var (Short «v3»)]]]]; Var (Short «v3»)]];
                           Con (SOME (Short «Move»))
                             [Lit (IntLit 0);
                              Con (SOME (Short «::»))
                                [Con NONE [Var (Short «v5»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])))])))) -/
def word_cse_add_to_data_aux_v : v :=
  Closure (merge_env from_wordProg_env_45 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v6"))
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                        Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                    Ident («namespace».Short (implode (lit "v4")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                    Ident («namespace».Short (implode (lit "v3")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                ast.If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "even"))), Ident («namespace».Short (implode (lit "v5")))])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v6")))])
                  (Con none
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Short
                                  (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                          Ident («namespace».Short (implode (lit "v3")))]]]],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Short
                                      (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "const"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                              Ident («namespace».Short (implode (lit "v3")))]]]],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Short
                                          (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem_fupd"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "balanced_map_insert"))),
                                                          Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "word_cse_recordtypeknowledgeseldefinstrs_mem"))),
                                                  Ident («namespace».Short (implode (lit "v3")))]]]],
                                  Ident («namespace».Short (implode (lit "v3")))]]],
                      Ident («namespace».Short (implode (lit "v6")))])),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (ast.If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "even"))),
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Con none
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "Move"))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Con none
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                            Ident («namespace».Short (implode (lit "v3")))]]]],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Short
                                        (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                Ident («namespace».Short (implode (lit "v3")))]]]],
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "Move"))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])))]))))

/- HOL4: from_wordProg_env_46 = write «word_cse_add_to_data_aux» word_cse_add_to_data_aux_v from_wordProg_env_45 -/
def from_wordProg_env_46 : sem_env v :=
  write (implode (lit "word_cse_add_to_data_aux")) word_cse_add_to_data_aux_v from_wordProg_env_45

/- HOL4: word_cse_add_to_data_v =
  Closure (merge_env from_wordProg_env_46 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v2»
          (Fun «v5»
             (Let (SOME «v1») (App Opapp [Var (Short «word_cse_insttonumlist»); Var (Short «v2»)])
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «word_cse_add_to_data_aux»); Var (Short «v3»)]; Var (Short «v4»)];
                       Var (Short «v1»)]; Con (SOME (Short «Inst_1»)) [Var (Short «v5»)]]))))) -/
def word_cse_add_to_data_v : v :=
  Closure (merge_env from_wordProg_env_46 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v5"))
          (Let (some (implode (lit "v1")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "word_cse_insttonumlist"))),
                Ident («namespace».Short (implode (lit "v2")))])
            (App Opapp
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_add_to_data_aux"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Ident («namespace».Short (implode (lit "v1")))],
                Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Ident («namespace».Short (implode (lit "v5")))]])))))

/- HOL4: from_wordProg_env_47 = write «word_cse_add_to_data» word_cse_add_to_data_v from_wordProg_env_46 -/
def from_wordProg_env_47 : sem_env v :=
  write (implode (lit "word_cse_add_to_data")) word_cse_add_to_data_v from_wordProg_env_46

/- HOL4: word_cse_register_read_v =
  Closure (merge_env from_wordProg_env_47 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If
          (Log Andalso (App (Arith Not BoolT) [App Opapp [Var (Short «even»); Var (Short «v2»)]])
             (App Opapp
                [App Opapp
                   [Var (Short «word_cse_keep_data»);
                    App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v1»)]];
                 Var (Short «v2»)]))
          (App Opapp
             [App Opapp
                [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                 App Opapp
                   [Var (Short «const»);
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v2»)];
                       App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v1»)]]]];
              Var (Short «v1»)]) (Var (Short «v1»)))) -/
def word_cse_register_read_v : v :=
  Closure (merge_env from_wordProg_env_47 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (Log Andalso
          (App (Arith ast.Not BoolT)
            [App Opapp
                [Ident («namespace».Short (implode (lit "even"))), Ident («namespace».Short (implode (lit "v2")))]])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_keep_data"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                      Ident («namespace».Short (implode (lit "v1")))]],
              Ident («namespace».Short (implode (lit "v2")))]))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "const"))),
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                            Ident («namespace».Short (implode (lit "v1")))]]]],
            Ident («namespace».Short (implode (lit "v1")))])
        (Ident («namespace».Short (implode (lit "v1"))))))

/- HOL4: from_wordProg_env_48 = write «word_cse_register_read» word_cse_register_read_v from_wordProg_env_47 -/
def from_wordProg_env_48 : sem_env v :=
  write (implode (lit "word_cse_register_read")) word_cse_register_read_v from_wordProg_env_47

/- HOL4: word_cse_register_reads_v =
  Recclosure (merge_env from_wordProg_env_48 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_register_reads»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «word_cse_register_reads»);
                   App Opapp [App Opapp [Var (Short «word_cse_register_read»); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «word_cse_register_reads» -/
def word_cse_register_reads_v : v :=
  Recclosure (merge_env from_wordProg_env_48 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_register_reads"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_register_reads"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_cse_register_read"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "word_cse_register_reads"))

/- HOL4: from_wordProg_env_49 = write «word_cse_register_reads» word_cse_register_reads_v from_wordProg_env_48 -/
def from_wordProg_env_49 : sem_env v :=
  write (implode (lit "word_cse_register_reads")) word_cse_register_reads_v from_wordProg_env_48

/- HOL4: word_cse_is_store_v =
  Closure (merge_env from_wordProg_env_49 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Load»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Load8»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Load16»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Load32»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Store»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Store8»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Store16»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Store32»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_cse_is_store_v : v :=
  Closure (merge_env from_wordProg_env_49 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Store")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_50 = write «word_cse_is_store» word_cse_is_store_v from_wordProg_env_49 -/
def from_wordProg_env_50 : sem_env v :=
  write (implode (lit "word_cse_is_store")) word_cse_is_store_v from_wordProg_env_49

/- HOL4: word_cse_add_to_load_aux_v =
  Closure (merge_env from_wordProg_env_50 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v6»
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp [Var (Short «balanced_map_lookup»); Var (Short «word_cse_listcmp»)]; Var (Short «v4»)];
                    App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem»); Var (Short «v3»)]])
                [(Pcon (SOME (Short «None»)) [],
                  If (App Opapp [Var (Short «even»); Var (Short «v5»)]) (Con NONE [Var (Short «v3»); Var (Short «v6»)])
                    (Con NONE
                       [App Opapp
                          [App Opapp
                             [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                              App Opapp
                                [Var (Short «const»);
                                 App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v5»)];
                                    App Opapp
                                      [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v3»)]]]];
                           App Opapp
                             [App Opapp
                                [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                 App Opapp
                                   [Var (Short «const»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v5»)];
                                       App Opapp
                                         [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]]]];
                              App Opapp
                                [App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem_fupd»);
                                    App Opapp
                                      [Var (Short «const»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «balanced_map_insert»); Var (Short «word_cse_listcmp»)];
                                                Var (Short «v4»)]; Var (Short «v5»)];
                                          App Opapp
                                            [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem»);
                                             Var (Short «v3»)]]]]; Var (Short «v3»)]]]; Var (Short «v6»)]));
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v2»)];
                           App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v3»)]];
                        Var (Short «v2»)])
                    (If (App Opapp [Var (Short «even»); Var (Short «v5»)])
                       (Con NONE
                          [Var (Short «v3»);
                           Con (SOME (Short «Move»))
                             [Lit (IntLit 0);
                              Con (SOME (Short «::»))
                                [Con NONE [Var (Short «v5»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])
                       (Con NONE
                          [App Opapp
                             [App Opapp
                                [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                 App Opapp
                                   [Var (Short «const»);
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)]; Var (Short «v2»)];
                                       App Opapp
                                         [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                          Var (Short «v3»)]]]];
                              App Opapp
                                [App Opapp
                                   [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                    App Opapp
                                      [Var (Short «const»);
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)];
                                             Var (Short «v5»)];
                                          App Opapp
                                            [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                             Var (Short «v3»)]]]]; Var (Short «v3»)]];
                           Con (SOME (Short «Move»))
                             [Lit (IntLit 0);
                              Con (SOME (Short «::»))
                                [Con NONE [Var (Short «v5»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])))])))) -/
def word_cse_add_to_load_aux_v : v :=
  Closure (merge_env from_wordProg_env_50 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v6"))
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "balanced_map_lookup"))),
                        Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                    Ident («namespace».Short (implode (lit "v4")))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem"))),
                    Ident («namespace».Short (implode (lit "v3")))]])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                ast.If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "even"))), Ident («namespace».Short (implode (lit "v5")))])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v6")))])
                  (Con none
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Short
                                  (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                          Ident («namespace».Short (implode (lit "v3")))]]]],
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Short
                                      (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "const"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                              Ident («namespace».Short (implode (lit "v3")))]]]],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Short
                                          (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem_fupd"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "balanced_map_insert"))),
                                                          Ident («namespace».Short (implode (lit "word_cse_listcmp")))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem"))),
                                                  Ident («namespace».Short (implode (lit "v3")))]]]],
                                  Ident («namespace».Short (implode (lit "v3")))]]],
                      Ident («namespace».Short (implode (lit "v6")))])),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (ast.If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "even"))),
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Con none
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "Move"))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Con none
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                            Ident («namespace».Short (implode (lit "v3")))]]]],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Short
                                        (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "const"))),
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                    Ident («namespace».Short (implode (lit "v2")))],
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                Ident («namespace».Short (implode (lit "v3")))]]]],
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "Move"))))
                          [Lit (IntLit (int_of_num 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])))]))))

/- HOL4: from_wordProg_env_51 = write «word_cse_add_to_load_aux» word_cse_add_to_load_aux_v from_wordProg_env_50 -/
def from_wordProg_env_51 : sem_env v :=
  write (implode (lit "word_cse_add_to_load_aux")) word_cse_add_to_load_aux_v from_wordProg_env_50

/- HOL4: word_cse_memoptonum_v =
  Closure (merge_env from_wordProg_env_51 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Load»)) [],Lit (IntLit 21)); (Pcon (SOME (Short «Load8»)) [],Lit (IntLit 22));
        (Pcon (SOME (Short «Load16»)) [],Lit (IntLit 46)); (Pcon (SOME (Short «Load32»)) [],Lit (IntLit 44));
        (Pcon (SOME (Short «Store»)) [],Lit (IntLit 23)); (Pcon (SOME (Short «Store8»)) [],Lit (IntLit 47));
        (Pcon (SOME (Short «Store16»)) [],Lit (IntLit 24)); (Pcon (SOME (Short «Store32»)) [],Lit (IntLit 45))]) -/
def word_cse_memoptonum_v : v :=
  Closure (merge_env from_wordProg_env_51 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Load")))) [], Lit (IntLit (int_of_num 21))),
        (Pcon (some («namespace».Short (implode (lit "Load8")))) [], Lit (IntLit (int_of_num 22))),
        (Pcon (some («namespace».Short (implode (lit "Load16")))) [], Lit (IntLit (int_of_num 46))),
        (Pcon (some («namespace».Short (implode (lit "Load32")))) [], Lit (IntLit (int_of_num 44))),
        (Pcon (some («namespace».Short (implode (lit "Store")))) [], Lit (IntLit (int_of_num 23))),
        (Pcon (some («namespace».Short (implode (lit "Store8")))) [], Lit (IntLit (int_of_num 47))),
        (Pcon (some («namespace».Short (implode (lit "Store16")))) [], Lit (IntLit (int_of_num 24))),
        (Pcon (some («namespace».Short (implode (lit "Store32")))) [], Lit (IntLit (int_of_num 45)))])

/- HOL4: from_wordProg_env_52 = write «word_cse_memoptonum» word_cse_memoptonum_v from_wordProg_env_51 -/
def from_wordProg_env_52 : sem_env v :=
  write (implode (lit "word_cse_memoptonum")) word_cse_memoptonum_v from_wordProg_env_51

/- HOL4: word_cse_loadtonumlist_v =
  Closure (merge_env from_wordProg_env_52 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App Opapp [Var (Short «word_cse_memoptonum»); Var (Short «v3»)];
              Con (SOME (Short «::»))
                [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 100)];
                 Con (SOME (Short «::»))
                   [App Opapp [Var (Short «word_cse_inttonum»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]))) -/
def word_cse_loadtonumlist_v : v :=
  Closure (merge_env from_wordProg_env_52 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_cse_memoptonum"))),
                Ident («namespace».Short (implode (lit "v3")))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 100))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_inttonum"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]])))

/- HOL4: from_wordProg_env_53 = write «word_cse_loadtonumlist» word_cse_loadtonumlist_v from_wordProg_env_52 -/
def from_wordProg_env_53 : sem_env v :=
  write (implode (lit "word_cse_loadtonumlist")) word_cse_loadtonumlist_v from_wordProg_env_52

/- HOL4: word_cse_fpwrites_v =
  Closure (merge_env from_wordProg_env_53 (merge_env reg_allocProg_env_149 init_env)) «v43»
    (Mat (Var (Short «v43»))
       [(Pcon (SOME (Short «Fpless»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Fplessequal»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Fpequal»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
         Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «Fpabs»)) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpneg»)) [Pvar «v13»; Pvar «v12»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpadd»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpsub»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpmul»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpdiv»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpfma»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpmov»)) [Pvar «v32»; Pvar «v31»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Con (SOME (Short «::»))
           [Var (Short «v35»); Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fptoint»)) [Pvar «v40»; Pvar «v39»],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «Fpfromint»)) [Pvar «v42»; Pvar «v41»],Con (SOME (Short «[]»)) [])]) -/
def word_cse_fpwrites_v : v :=
  Closure (merge_env from_wordProg_env_53 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v43"))
    (Mat (Ident («namespace».Short (implode (lit "v43"))))
      [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v6"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v9"))), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
            [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
            [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v35"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v34"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
          Con (some («namespace».Short (implode (lit "[]")))) [])])

/- HOL4: from_wordProg_env_54 = write «word_cse_fpwrites» word_cse_fpwrites_v from_wordProg_env_53 -/
def from_wordProg_env_54 : sem_env v :=
  write (implode (lit "word_cse_fpwrites")) word_cse_fpwrites_v from_wordProg_env_53

/- HOL4: word_cse_word_cseinst_v =
  Closure (merge_env from_wordProg_env_54 (merge_env reg_allocProg_env_149 init_env)) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Skip»)) [],
            Con NONE [Var (Short «v17»); Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Skip»)) []]]);
           (Pcon (SOME (Short «Const_1»)) [Pvar «v3»; Pvar «v2»],
            Let (SOME «v1»)
              (App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v17»)]; Var (Short «v3»)])
              (If (App Opapp [Var (Short «even»); Var (Short «v3»)])
                 (Con NONE
                    [Var (Short «v1»);
                     Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v3»); Var (Short «v2»)]]])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «word_cse_add_to_data_const»); Var (Short «v1»)]; Var (Short «v3»)];
                     Var (Short «v2»)])));
           (Pcon (SOME (Short «Arith»)) [Pvar «v8»],
            Let (SOME «v7») (App Opapp [Var (Short «word_cse_firstregofarith»); Var (Short «v8»)])
              (Let (SOME «v6»)
                 (App Opapp
                    [App Opapp [Var (Short «word_cse_invalidate_regs»); Var (Short «v17»)];
                     App Opapp [Var (Short «word_cse_arithwrites»); Var (Short «v8»)]])
                 (Let (SOME «v5»)
                    (App Opapp [App Opapp [Var (Short «word_cse_canonicalarith»); Var (Short «v6»)]; Var (Short «v8»)])
                    (Let (SOME «v4») (App Opapp [Var (Short «word_cse_arithreads»); Var (Short «v5»)])
                       (If
                          (Log Andalso (App Opapp [Var (Short «word_cse_can_mem_arith»); Var (Short «v5»)])
                             (App (Arith Not BoolT)
                                [App Opapp
                                   [App Opapp [Var (Short «bool_in»); Var (Short «v7»)];
                                    App Opapp [Var (Short «list_list_to_set»); Var (Short «v4»)]]]))
                          (App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «word_cse_add_to_data»);
                                       App Opapp
                                         [App Opapp [Var (Short «word_cse_register_reads»); Var (Short «v6»)];
                                          Var (Short «v4»)]]; Var (Short «v7»)];
                                 Con (SOME (Short «Arith»)) [Var (Short «v5»)]];
                              Con (SOME (Short «Arith»)) [Var (Short «v8»)]])
                          (Con NONE
                             [Var (Short «v6»);
                              Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Arith»)) [Var (Short «v8»)]]]))))));
           (Pcon (SOME (Short «Mem»)) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
            Mat (Var (Short «v13»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v12»; Pvar «v11»],
                If (App Opapp [Var (Short «word_cse_is_store»); Var (Short «v15»)])
                  (Con NONE
                     [App Opapp
                        [App Opapp
                           [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem_fupd»);
                            App Opapp [Var (Short «const»); Var (Short «balanced_map_empty»)]]; Var (Short «v17»)];
                      Con (SOME (Short «Inst_1»))
                        [Con (SOME (Short «Mem»))
                           [Var (Short «v15»); Var (Short «v14»);
                            Con (SOME (Short «Addr»)) [Var (Short «v12»); Var (Short «v11»)]]]])
                  (Let (SOME «v10»)
                     (App Opapp
                        [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v17»)]; Var (Short «v14»)])
                     (If
                        (Log Orelse (App Opapp [Var (Short «even»); Var (Short «v14»)])
                           (Log Orelse (App Opapp [Var (Short «even»); Var (Short «v12»)])
                              (App (Test Equal IntT) [Var (Short «v12»); Var (Short «v14»)])))
                        (Con NONE
                           [Var (Short «v10»);
                            Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Mem»))
                                 [Var (Short «v15»); Var (Short «v14»);
                                  Con (SOME (Short «Addr»)) [Var (Short «v12»); Var (Short «v11»)]]]])
                        (Let (SOME «v9»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v14»)];
                                  Var (Short «v10»)]; Var (Short «v12»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «word_cse_add_to_load_aux»);
                                        App Opapp
                                          [App Opapp [Var (Short «word_cse_register_read»); Var (Short «v10»)];
                                           Var (Short «v9»)]]; Var (Short «v14»)];
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «word_cse_loadtonumlist»); Var (Short «v15»)];
                                        Var (Short «v9»)]; Var (Short «v11»)]];
                               Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Mem»))
                                    [Var (Short «v15»); Var (Short «v14»);
                                     Con (SOME (Short «Addr»)) [Var (Short «v12»); Var (Short «v11»)]]]])))))]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v16»],
            Con NONE
              [App Opapp
                 [App Opapp [Var (Short «word_cse_invalidate_regs»); Var (Short «v17»)];
                  App Opapp [Var (Short «word_cse_fpwrites»); Var (Short «v16»)]];
               Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Fp»)) [Var (Short «v16»)]]])])) -/
def word_cse_word_cseinst_v : v :=
  Closure (merge_env from_wordProg_env_54 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
            Con none
              [Ident («namespace».Short (implode (lit "v17"))),
                Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Skip")))) []]]),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Let (some (implode (lit "v1")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                      Ident («namespace».Short (implode (lit "v17")))],
                  Ident («namespace».Short (implode (lit "v3")))])
              (ast.If
                (App Opapp
                  [Ident («namespace».Short (implode (lit "even"))), Ident («namespace».Short (implode (lit "v3")))])
                (Con none
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con (some («namespace».Short (implode (lit "Inst_1"))))
                      [Con (some («namespace».Short (implode (lit "Const_1"))))
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v2")))]]])
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_add_to_data_const"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]))),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v8"))],
            Let (some (implode (lit "v7")))
              (App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_firstregofarith"))),
                  Ident («namespace».Short (implode (lit "v8")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_invalidate_regs"))),
                        Ident («namespace».Short (implode (lit "v17")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_arithwrites"))),
                        Ident («namespace».Short (implode (lit "v8")))]])
                (Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_canonicalarith"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  (Let (some (implode (lit "v4")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_arithreads"))),
                        Ident («namespace».Short (implode (lit "v5")))])
                    (ast.If
                      (Log Andalso
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_can_mem_arith"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (App (Arith ast.Not BoolT)
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bool_in"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                                    Ident («namespace».Short (implode (lit "v4")))]]]))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_cse_add_to_data"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_cse_register_reads"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v4")))]],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "Arith"))))
                                [Ident («namespace».Short (implode (lit "v5")))]],
                          Con (some («namespace».Short (implode (lit "Arith"))))
                            [Ident («namespace».Short (implode (lit "v8")))]])
                      (Con none
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Ident («namespace».Short (implode (lit "v8")))]]])))))),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
            Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  ast.If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_is_store"))),
                        Ident («namespace».Short (implode (lit "v15")))])
                    (Con none
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    Ident («namespace».Short (implode (lit "balanced_map_empty")))]],
                            Ident («namespace».Short (implode (lit "v17")))],
                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Con (some («namespace».Short (implode (lit "Mem"))))
                              [Ident («namespace».Short (implode (lit "v15"))),
                                Ident («namespace».Short (implode (lit "v14"))),
                                Con (some («namespace».Short (implode (lit "Addr"))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Ident («namespace».Short (implode (lit "v11")))]]]])
                    (Let (some (implode (lit "v10")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          Ident («namespace».Short (implode (lit "v14")))])
                      (ast.If
                        (Log Orelse
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "even"))),
                              Ident («namespace».Short (implode (lit "v14")))])
                          (Log Orelse
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "even"))),
                                Ident («namespace».Short (implode (lit "v12")))])
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v12"))),
                                Ident («namespace».Short (implode (lit "v14")))])))
                        (Con none
                          [Ident («namespace».Short (implode (lit "v10"))),
                            Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Mem"))))
                                  [Ident («namespace».Short (implode (lit "v15"))),
                                    Ident («namespace».Short (implode (lit "v14"))),
                                    Con (some («namespace».Short (implode (lit "Addr"))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Ident («namespace».Short (implode (lit "v11")))]]]])
                        (Let (some (implode (lit "v9")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v12")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_cse_add_to_load_aux"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "word_cse_register_read"))),
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              Ident («namespace».Short (implode (lit "v9")))]],
                                      Ident («namespace».Short (implode (lit "v14")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_cse_loadtonumlist"))),
                                              Ident («namespace».Short (implode (lit "v15")))],
                                          Ident («namespace».Short (implode (lit "v9")))],
                                      Ident («namespace».Short (implode (lit "v11")))]],
                              Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Ident («namespace».Short (implode (lit "v15"))),
                                      Ident («namespace».Short (implode (lit "v14"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v12"))),
                                          Ident («namespace».Short (implode (lit "v11")))]]]])))))]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v16"))],
            Con none
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_invalidate_regs"))),
                        Ident («namespace».Short (implode (lit "v17")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_fpwrites"))),
                        Ident («namespace».Short (implode (lit "v16")))]],
                Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Fp"))))
                      [Ident («namespace».Short (implode (lit "v16")))]]])]))

/- HOL4: from_wordProg_env_55 = write «word_cse_word_cseinst» word_cse_word_cseinst_v from_wordProg_env_54 -/
def from_wordProg_env_55 : sem_env v :=
  write (implode (lit "word_cse_word_cseinst")) word_cse_word_cseinst_v from_wordProg_env_54

/- HOL4: word_cse_canonicalmoveregs_v =
  Closure (merge_env from_wordProg_env_55 (merge_env reg_allocProg_env_149 init_env)) «v16»
    (Fun «v17»
       (Let (SOME «v15»)
          (App Opapp
             [App Opapp [Var (Short «word_cse_register_reads»); Var (Short «v16»)];
              App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v17»)]])
          (If
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «all»));
                    App Opapp
                      [Var (Short «word_cse_keep_data»);
                       App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v15»)]]];
                 App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v17»)]])
             (Let (SOME «v11»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «filter»));
                       Fun «v14»
                         (Mat (Var (Short «v14»))
                            [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                              Log Andalso (App (Arith Not BoolT) [App Opapp [Var (Short «even»); Var (Short «v13»)]])
                                (App (Arith Not BoolT) [App Opapp [Var (Short «even»); Var (Short «v12»)]]))])];
                    Var (Short «v17»)])
                (Let (SOME «v7»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v10»
                            (Mat (Var (Short «v10»))
                               [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                 Con NONE
                                   [Var (Short «v9»);
                                    App Opapp
                                      [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v15»)];
                                       Var (Short «v8»)]])])]; Var (Short «v11»)])
                   (Let (SOME «v6»)
                      (App Opapp
                         [App Opapp [Var (Short «word_cse_map_insert»); Var (Short «v7»)];
                          App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»); Var (Short «v15»)]])
                      (Let (SOME «v2»)
                         (App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»));
                                Fun «v5»
                                  (Mat (Var (Short «v5»))
                                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],Con NONE [Var (Short «v3»); Var (Short «v4»)])])];
                             Var (Short «v7»)])
                         (Let (SOME «v1»)
                            (App Opapp
                               [App Opapp [Var (Short «word_cse_map_insert»); Var (Short «v2»)];
                                App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»); Var (Short «v15»)]])
                            (App Opapp
                               [App Opapp
                                  [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                   App Opapp [Var (Short «const»); Var (Short «v6»)]];
                                App Opapp
                                  [App Opapp
                                     [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                      App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v15»)]]))))))
             (Var (Short «word_cse_empty_data»))))) -/
def word_cse_canonicalmoveregs_v : v :=
  Closure (merge_env from_wordProg_env_55 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v17"))
      (Let (some (implode (lit "v15")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_cse_register_reads"))),
                Ident («namespace».Short (implode (lit "v16")))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "snd")))],
                Ident («namespace».Short (implode (lit "v17")))]])
        (ast.If
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_cse_keep_data"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                          Ident («namespace».Short (implode (lit "v15")))]]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Ident («namespace».Short (implode (lit "fst")))],
                  Ident («namespace».Short (implode (lit "v17")))]])
          (Let (some (implode (lit "v11")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                    Fun (implode (lit "v14"))
                      (Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Log Andalso
                              (App (Arith ast.Not BoolT)
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "even"))),
                                      Ident («namespace».Short (implode (lit "v13")))]])
                              (App (Arith ast.Not BoolT)
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "even"))),
                                      Ident («namespace».Short (implode (lit "v12")))]]))])],
                Ident («namespace».Short (implode (lit "v17")))])
            (Let (some (implode (lit "v7")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v10"))
                        (Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_cse_canonicalregs"))),
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Ident («namespace».Short (implode (lit "v8")))]])])],
                  Ident («namespace».Short (implode (lit "v11")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_map_insert"))),
                        Ident («namespace».Short (implode (lit "v7")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                        Ident («namespace».Short (implode (lit "v15")))]])
                (Let (some (implode (lit "v2")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v5"))
                            (Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Ident («namespace».Short (implode (lit "v4")))])])],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (Let (some (implode (lit "v1")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_map_insert"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                            Ident («namespace».Short (implode (lit "v15")))]])
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                Ident («namespace».Short (implode (lit "v6")))]],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Short
                                    (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "const"))),
                                    Ident («namespace».Short (implode (lit "v1")))]],
                            Ident («namespace».Short (implode (lit "v15")))]]))))))
          (Ident («namespace».Short (implode (lit "word_cse_empty_data")))))))

/- HOL4: from_wordProg_env_56 = write «word_cse_canonicalmoveregs» word_cse_canonicalmoveregs_v from_wordProg_env_55 -/
def from_wordProg_env_56 : sem_env v :=
  write (implode (lit "word_cse_canonicalmoveregs")) word_cse_canonicalmoveregs_v from_wordProg_env_55

/- HOL4: word_cse_dest_var_v =
  Closure (merge_env from_wordProg_env_56 (merge_env reg_allocProg_env_149 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v2»)]);
        (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Op»)) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Shift_2»)) [Pvar «v9»; Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) [])]) -/
def word_cse_dest_var_v : v :=
  Closure (merge_env from_wordProg_env_56 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Op")))) [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_wordProg_env_57 = write «word_cse_dest_var» word_cse_dest_var_v from_wordProg_env_56 -/
def from_wordProg_env_57 : sem_env v :=
  write (implode (lit "word_cse_dest_var")) word_cse_dest_var_v from_wordProg_env_56

/- HOL4: word_cse_opcurrheaptonumlist_v =
  Closure (merge_env from_wordProg_env_57 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «::»))
          [Lit (IntLit 0);
           Con (SOME (Short «::»))
             [App Opapp [Var (Short «word_cse_arithoptonum»); Var (Short «v1»)];
              Con (SOME (Short «::»))
                [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 100)]; Con (SOME (Short «[]»)) []]]])) -/
def word_cse_opcurrheaptonumlist_v : v :=
  Closure (merge_env from_wordProg_env_57 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (IntLit (int_of_num 0)),
          Con (some («namespace».Short (implode (lit "::"))))
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_cse_arithoptonum"))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 100))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: from_wordProg_env_58 = write «word_cse_opcurrheaptonumlist» word_cse_opcurrheaptonumlist_v from_wordProg_env_57 -/
def from_wordProg_env_58 : sem_env v :=
  write (implode (lit "word_cse_opcurrheaptonumlist")) word_cse_opcurrheaptonumlist_v from_wordProg_env_57

/- HOL4: word_cse_word_cse_v =
  Recclosure (merge_env from_wordProg_env_58 (merge_env reg_allocProg_env_149 init_env))
    [(«word_cse_word_cse»,«v101»,
      Fun «v102»
        (Mat (Var (Short «v102»))
           [(Pcon (SOME (Short «Skip_1»)) [],Con NONE [Var (Short «v101»); Con (SOME (Short «Skip_1»)) []]);
            (Pcon (SOME (Short «Move»)) [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1»)
               (App Opapp [App Opapp [Var (Short «word_cse_canonicalmoveregs»); Var (Short «v101»)]; Var (Short «v2»)])
               (Con NONE [Var (Short «v1»); Con (SOME (Short «Move»)) [Var (Short «v3»); Var (Short «v2»)]]));
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp [App Opapp [Var (Short «word_cse_word_cseinst»); Var (Short «v101»)]; Var (Short «v7»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],Con NONE [Var (Short «v5»); Var (Short «v4»)])]));
            (Pcon (SOME (Short «Assign»)) [Pvar «v9»; Pvar «v8»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Assign»)) [Var (Short «v9»); Var (Short «v8»)]]);
            (Pcon (SOME (Short «Get»)) [Pvar «v13»; Pvar «v12»],
             Let (SOME «v11»)
               (App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v101»)]; Var (Short «v13»)])
               (Mat
                  (App Opapp
                     [App Opapp
                        [Var (Long «Alist» (Short «lookup»));
                         App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem»); Var (Short «v11»)]];
                      Var (Short «v12»)])
                  [(Pcon (SOME (Short «None»)) [],
                    If (App Opapp [Var (Short «even»); Var (Short «v13»)])
                      (Con NONE [Var (Short «v11»); Con (SOME (Short «Get»)) [Var (Short «v13»); Var (Short «v12»)]])
                      (Con NONE
                         [App Opapp
                            [App Opapp
                               [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                App Opapp
                                  [Var (Short «const»);
                                   App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v13»)];
                                         Var (Short «v13»)];
                                      App Opapp
                                        [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                         Var (Short «v11»)]]]];
                             App Opapp
                               [App Opapp
                                  [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                   App Opapp
                                     [Var (Short «const»);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v13»)];
                                            Var (Short «v13»)];
                                         App Opapp
                                           [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                            Var (Short «v11»)]]]];
                                App Opapp
                                  [App Opapp
                                     [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem_fupd»);
                                      App Opapp
                                        [Var (Short «const»);
                                         Con (SOME (Short «::»))
                                           [Con NONE [Var (Short «v12»); Var (Short «v13»)];
                                            App Opapp
                                              [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem»);
                                               Var (Short «v11»)]]]]; Var (Short «v11»)]]];
                          Con (SOME (Short «Get»)) [Var (Short «v13»); Var (Short «v12»)]]));
                   (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                    If (App Opapp [Var (Short «even»); Var (Short «v13»)])
                      (Con NONE
                         [Var (Short «v11»);
                          Con (SOME (Short «Move»))
                            [Lit (IntLit 1);
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Var (Short «v13»);
                                   App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v10»)];
                                         App Opapp
                                           [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                            Var (Short «v11»)]]; Var (Short «v10»)]]; Con (SOME (Short «[]»)) []]]])
                      (Con NONE
                         [App Opapp
                            [App Opapp
                               [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                App Opapp
                                  [Var (Short «const»);
                                   App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v13»)];
                                         Var (Short «v10»)];
                                      App Opapp
                                        [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                         Var (Short «v11»)]]]];
                             App Opapp
                               [App Opapp
                                  [Var (Short «word_cse_recordtypeknowledgeseldefto_latest_fupd»);
                                   App Opapp
                                     [Var (Short «const»);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v10»)];
                                            Var (Short «v13»)];
                                         App Opapp
                                           [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                            Var (Short «v11»)]]]]; Var (Short «v11»)]];
                          Con (SOME (Short «Move»))
                            [Lit (IntLit 1);
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [Var (Short «v13»);
                                   App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v10»)];
                                         App Opapp
                                           [Var (Short «word_cse_recordtypeknowledgeseldefto_latest»);
                                            Var (Short «v11»)]]; Var (Short «v10»)]]; Con (SOME (Short «[]»)) []]]]))]));
            (Pcon (SOME (Short «Set_1»)) [Pvar «v20»; Pvar «v19»],
             If (App Equality [Var (Short «v20»); Con (SOME (Long «from_stackProg» (Short «Currheap»))) []])
               (Con NONE
                  [Var (Short «word_cse_empty_data»); Con (SOME (Short «Set_1»)) [Var (Short «v20»); Var (Short «v19»)]])
               (Let (SOME «v15»)
                  (App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «filter»));
                         Fun «v18»
                           (Mat (Var (Short «v18»))
                              [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                App (Arith Not BoolT) [App Equality [Var (Short «v17»); Var (Short «v20»)]])])];
                      App Opapp [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem»); Var (Short «v101»)]])
                  (Mat (App Opapp [Var (Short «word_cse_dest_var»); Var (Short «v19»)])
                     [(Pcon (SOME (Short «None»)) [],
                       Con NONE
                         [App Opapp
                            [App Opapp
                               [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem_fupd»);
                                App Opapp [Var (Short «const»); Var (Short «v15»)]]; Var (Short «v101»)];
                          Con (SOME (Short «Set_1»)) [Var (Short «v20»); Var (Short «v19»)]]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                       If (App Opapp [Var (Short «even»); Var (Short «v14»)])
                         (Con NONE
                            [App Opapp
                               [App Opapp
                                  [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem_fupd»);
                                   App Opapp [Var (Short «const»); Var (Short «v15»)]]; Var (Short «v101»)];
                             Con (SOME (Short «Set_1»)) [Var (Short «v20»); Var (Short «v19»)]])
                         (Con NONE
                            [App Opapp
                               [App Opapp
                                  [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical_fupd»);
                                   App Opapp
                                     [Var (Short «const»);
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v14»)];
                                            App Opapp
                                              [App Opapp
                                                 [App Opapp [Var (Short «misc_lookup_any»); Var (Short «v14»)];
                                                  App Opapp
                                                    [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                                     Var (Short «v101»)]]; Var (Short «v14»)]];
                                         App Opapp
                                           [Var (Short «word_cse_recordtypeknowledgeseldefto_canonical»);
                                            Var (Short «v101»)]]]];
                                App Opapp
                                  [App Opapp
                                     [Var (Short «word_cse_recordtypeknowledgeseldefgets_mem_fupd»);
                                      App Opapp
                                        [Var (Short «const»);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Var (Short «v20»);
                                               App Opapp
                                                 [App Opapp [Var (Short «word_cse_canonicalregs»); Var (Short «v101»)];
                                                  Var (Short «v14»)]]; Var (Short «v15»)]]]; Var (Short «v101»)]];
                             Con (SOME (Short «Set_1»)) [Var (Short «v20»); Var (Short «v19»)]]))])));
            (Pcon (SOME (Short «Store_1»)) [Pvar «v22»; Pvar «v21»],
             Con NONE
               [App Opapp
                  [App Opapp
                     [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem_fupd»);
                      App Opapp [Var (Short «const»); Var (Short «balanced_map_empty»)]]; Var (Short «v101»)];
                Con (SOME (Short «Store_1»)) [Var (Short «v22»); Var (Short «v21»)]]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v26»],
             Let (SOME «v25»)
               (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «v101»)]; Var (Short «v26»)])
               (Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                    Con NONE [Var (Short «v24»); Con (SOME (Short «Mustterminate»)) [Var (Short «v23»)]])]));
            (Pcon (SOME (Short «Call_1»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
             Con NONE
               [Var (Short «word_cse_empty_data»);
                Con (SOME (Short «Call_1»)) [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»)]]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v38»; Pvar «v37»],
             Let (SOME «v36»)
               (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «v101»)]; Var (Short «v38»)])
               (Mat (Var (Short «v36»))
                  [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                    Let (SOME «v33»)
                      (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «v35»)]; Var (Short «v37»)])
                      (Mat (Var (Short «v33»))
                         [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                           Con NONE
                             [Var (Short «v32»); Con (SOME (Short «Seq_2»)) [Var (Short «v34»); Var (Short «v31»)]])]))]));
            (Pcon (SOME (Short «If»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
             Let (SOME «v44»)
               (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «v101»)]; Var (Short «v46»)])
               (Mat (Var (Short «v44»))
                  [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                    Let (SOME «v41»)
                      (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «v101»)]; Var (Short «v45»)])
                      (Mat (Var (Short «v41»))
                         [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                           Con NONE
                             [App Opapp
                                [App Opapp [Var (Short «word_cse_merge_data»); Var (Short «v43»)]; Var (Short «v40»)];
                              Con (SOME (Short «If»))
                                [Var (Short «v49»); Var (Short «v48»); Var (Short «v47»); Var (Short «v42»);
                                 Var (Short «v39»)]])]))]));
            (Pcon (SOME (Short «Loop»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],
             Let (SOME «v52»)
               (App Opapp
                  [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «word_cse_empty_data»)]; Var (Short «v54»)])
               (Mat (Var (Short «v52»))
                  [(Pcon NONE [Pvar «v51»; Pvar «v50»],
                    Con NONE
                      [Var (Short «word_cse_empty_data»);
                       Con (SOME (Short «Loop»)) [Var (Short «v55»); Var (Short «v50»); Var (Short «v53»)]])]));
            (Pcon (SOME (Short «Alloc»)) [Pvar «v57»; Pvar «v56»],
             Con NONE
               [Var (Short «word_cse_empty_data»); Con (SOME (Short «Alloc»)) [Var (Short «v57»); Var (Short «v56»)]]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»],
             Let (SOME «v58»)
               (App Opapp
                  [App Opapp [Var (Short «word_cse_invalidate_regs»); Var (Short «v101»)];
                   Con (SOME (Short «::»))
                     [Var (Short «v63»);
                      Con (SOME (Short «::»))
                        [Var (Short «v62»);
                         Con (SOME (Short «::»))
                           [Var (Short «v61»); Con (SOME (Short «::»)) [Var (Short «v60»); Con (SOME (Short «[]»)) []]]]]])
               (Con NONE
                  [App Opapp
                     [App Opapp
                        [Var (Short «word_cse_recordtypeknowledgeseldefloads_mem_fupd»);
                         App Opapp [Var (Short «const»); Var (Short «balanced_map_empty»)]]; Var (Short «v58»)];
                   Con (SOME (Short «Storeconsts»))
                     [Var (Short «v63»); Var (Short «v62»); Var (Short «v61»); Var (Short «v60»); Var (Short «v59»)]]));
            (Pcon (SOME (Short «Raise»)) [Pvar «v64»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Raise»)) [Var (Short «v64»)]]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v66»; Pvar «v65»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Return_1»)) [Var (Short «v66»); Var (Short «v65»)]]);
            (Pcon (SOME (Short «Break»)) [Pvar «v67»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Break»)) [Var (Short «v67»)]]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v68»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Continue»)) [Var (Short «v68»)]]);
            (Pcon (SOME (Short «Tick»)) [],Con NONE [Var (Short «v101»); Con (SOME (Short «Tick»)) []]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v74»; Pvar «v73»; Pvar «v72»],
             Let (SOME «v71»)
               (App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v101»)]; Var (Short «v73»)])
               (If
                  (Log Orelse (App Opapp [Var (Short «even»); Var (Short «v72»)])
                     (App (Test Equal IntT) [Var (Short «v72»); Var (Short «v73»)]))
                  (Con NONE
                     [Var (Short «v71»);
                      Con (SOME (Short «Opcurrheap»)) [Var (Short «v74»); Var (Short «v73»); Var (Short «v72»)]])
                  (Let (SOME «v70»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_cse_canonicalregs'»); Var (Short «v73»)]; Var (Short «v71»)];
                         Var (Short «v72»)])
                     (Let (SOME «v69»)
                        (App Opapp
                           [App Opapp [Var (Short «word_cse_opcurrheaptonumlist»); Var (Short «v74»)];
                            Var (Short «v70»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [Var (Short «word_cse_add_to_data_aux»);
                                     App Opapp
                                       [App Opapp [Var (Short «word_cse_register_read»); Var (Short «v71»)];
                                        Var (Short «v70»)]]; Var (Short «v73»)]; Var (Short «v69»)];
                            Con (SOME (Short «Opcurrheap»)) [Var (Short «v74»); Var (Short «v73»); Var (Short «v72»)]])))));
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v77»; Pvar «v76»],
             Let (SOME «v75»)
               (App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v101»)]; Var (Short «v77»)])
               (App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «word_cse_add_to_data_aux»); Var (Short «v75»)]; Var (Short «v77»)];
                      Con (SOME (Short «::»))
                        [Lit (IntLit 48); Con (SOME (Short «::»)) [Var (Short «v76»); Con (SOME (Short «[]»)) []]]];
                   Con (SOME (Short «Locvalue»)) [Var (Short «v77»); Var (Short «v76»)]]));
            (Pcon (SOME (Short «Install»)) [Pvar «v83»; Pvar «v82»; Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»],
             Con NONE
               [Var (Short «word_cse_empty_data»);
                Con (SOME (Short «Install»))
                  [Var (Short «v83»); Var (Short «v82»); Var (Short «v81»); Var (Short «v80»); Var (Short «v79»);
                   Var (Short «v78»)]]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v85»; Pvar «v84»],
             Con NONE [Var (Short «v101»); Con (SOME (Short «Databufferwrite»)) [Var (Short «v85»); Var (Short «v84»)]]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v91»; Pvar «v90»; Pvar «v89»; Pvar «v88»; Pvar «v87»; Pvar «v86»],
             Con NONE
               [Var (Short «word_cse_empty_data»);
                Con (SOME (Short «Ffi»))
                  [Var (Short «v91»); Var (Short «v90»); Var (Short «v89»); Var (Short «v88»); Var (Short «v87»);
                   Var (Short «v86»)]]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v95»; Pvar «v94»; Pvar «v93»],
             Let (SOME «v92»)
               (If (App Opapp [Var (Short «word_cse_is_store»); Var (Short «v95»)]) (Var (Short «v101»))
                  (App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v101»)]; Var (Short «v94»)]))
               (Con NONE
                  [Var (Short «v92»);
                   Con (SOME (Short «Shareinst»)) [Var (Short «v95»); Var (Short «v94»); Var (Short «v93»)]]));
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v100»; Pvar «v99»; Pvar «v98»; Pvar «v97»; Pvar «v96»],
             Con NONE
               [App Opapp [App Opapp [Var (Short «word_cse_invalidate_data»); Var (Short «v101»)]; Var (Short «v100»)];
                Con (SOME (Short «Ptreq»))
                  [Var (Short «v100»); Var (Short «v99»); Var (Short «v98»); Var (Short «v97»); Var (Short «v96»)]])]))]
    «word_cse_word_cse» -/
def word_cse_word_cse_v : v :=
  Recclosure (merge_env from_wordProg_env_58 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_cse_word_cse"), implode (lit "v101"),
        Fun (implode (lit "v102"))
          (Mat (Ident («namespace».Short (implode (lit "v102"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Skip_1")))) []]),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_canonicalmoveregs"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "Move"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]])),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v7"))],
                Let (some (implode (lit "v6")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_word_cseinst"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v4")))])])),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Assign"))))
                      [Ident («namespace».Short (implode (lit "v9"))),
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Let (some (implode (lit "v11")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v13")))])
                  (Mat
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem"))),
                                Ident («namespace».Short (implode (lit "v11")))]],
                        Ident («namespace».Short (implode (lit "v12")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "even"))),
                              Ident («namespace».Short (implode (lit "v13")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Con (some («namespace».Short (implode (lit "Get"))))
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  Ident («namespace».Short (implode (lit "v12")))]])
                          (Con none
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Short
                                          (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                                  Ident («namespace».Short (implode (lit "v11")))]]]],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                          Ident («namespace».Short (implode (lit "v13")))],
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                      Ident («namespace».Short (implode (lit "v11")))]]]],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem_fupd"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "const"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Ident («namespace».Short (implode (lit "v13")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode
                                                                (lit "word_cse_recordtypeknowledgeseldefgets_mem"))),
                                                          Ident («namespace».Short (implode (lit "v11")))]]]],
                                          Ident («namespace».Short (implode (lit "v11")))]]],
                              Con (some («namespace».Short (implode (lit "Get"))))
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  Ident («namespace».Short (implode (lit "v12")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
                        ast.If
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "even"))),
                              Ident («namespace».Short (implode (lit "v13")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 1)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v13"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                      Ident («namespace».Short (implode (lit "v11")))]],
                                              Ident («namespace».Short (implode (lit "v10")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (Con none
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Short
                                          (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Ident («namespace».Short (implode (lit "v10")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                                  Ident («namespace».Short (implode (lit "v11")))]]]],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "word_cse_recordtypeknowledgeseldefto_latest_fupd"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                      Ident («namespace».Short (implode (lit "v11")))]]]],
                                      Ident («namespace».Short (implode (lit "v11")))]],
                              Con (some («namespace».Short (implode (lit "Move"))))
                                [Lit (IntLit (int_of_num 1)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v13"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "misc_lookup_any"))),
                                                      Ident («namespace».Short (implode (lit "v10")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode
                                                            (lit "word_cse_recordtypeknowledgeseldefto_latest"))),
                                                      Ident («namespace».Short (implode (lit "v11")))]],
                                              Ident («namespace».Short (implode (lit "v10")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]))])),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                ast.If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v20"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "from_stackProg"))
                            («namespace».Short (implode (lit "Currheap")))))
                        []])
                  (Con none
                    [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                      Con (some («namespace».Short (implode (lit "Set_1"))))
                        [Ident («namespace».Short (implode (lit "v20"))),
                          Ident («namespace».Short (implode (lit "v19")))]])
                  (Let (some (implode (lit "v15")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                            Fun (implode (lit "v18"))
                              (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                    App (Arith ast.Not BoolT)
                                      [App Equality
                                          [Ident («namespace».Short (implode (lit "v17"))),
                                            Ident («namespace».Short (implode (lit "v20")))]])])],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem"))),
                            Ident («namespace».Short (implode (lit "v101")))]])
                    (Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_dest_var"))),
                          Ident («namespace».Short (implode (lit "v19")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Short
                                          (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem_fupd"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          Ident («namespace».Short (implode (lit "v15")))]],
                                  Ident («namespace».Short (implode (lit "v101")))],
                              Con (some («namespace».Short (implode (lit "Set_1"))))
                                [Ident («namespace».Short (implode (lit "v20"))),
                                  Ident («namespace».Short (implode (lit "v19")))]]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                          ast.If
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "even"))),
                                Ident («namespace».Short (implode (lit "v14")))])
                            (Con none
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem_fupd"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "const"))),
                                            Ident («namespace».Short (implode (lit "v15")))]],
                                    Ident («namespace».Short (implode (lit "v101")))],
                                Con (some («namespace».Short (implode (lit "Set_1"))))
                                  [Ident («namespace».Short (implode (lit "v20"))),
                                    Ident («namespace».Short (implode (lit "v19")))]])
                            (Con none
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "word_cse_recordtypeknowledgeseldefto_canonical_fupd"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "const"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                        Ident («namespace».Short (implode (lit "v14")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short (implode (lit "misc_lookup_any"))),
                                                                Ident («namespace».Short (implode (lit "v14")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                                                Ident («namespace».Short (implode (lit "v101")))]],
                                                        Ident («namespace».Short (implode (lit "v14")))]],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode
                                                          (lit "word_cse_recordtypeknowledgeseldefto_canonical"))),
                                                    Ident («namespace».Short (implode (lit "v101")))]]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_cse_recordtypeknowledgeseldefgets_mem_fupd"))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v20"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "word_cse_canonicalregs"))),
                                                                Ident («namespace».Short (implode (lit "v101")))],
                                                            Ident («namespace».Short (implode (lit "v14")))]],
                                                    Ident («namespace».Short (implode (lit "v15")))]]],
                                        Ident («namespace».Short (implode (lit "v101")))]],
                                Con (some («namespace».Short (implode (lit "Set_1"))))
                                  [Ident («namespace».Short (implode (lit "v20"))),
                                    Ident («namespace».Short (implode (lit "v19")))]]))]))),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Con none
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                Ident («namespace».Short (implode (lit "balanced_map_empty")))]],
                        Ident («namespace».Short (implode (lit "v101")))],
                    Con (some («namespace».Short (implode (lit "Store_1"))))
                      [Ident («namespace».Short (implode (lit "v22"))),
                        Ident («namespace».Short (implode (lit "v21")))]]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v26"))],
                Let (some (implode (lit "v25")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v26")))])
                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v24"))),
                            Con (some («namespace».Short (implode (lit "Mustterminate"))))
                              [Ident («namespace».Short (implode (lit "v23")))]])])),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                    Pvar (implode (lit "v27"))],
                Con none
                  [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                    Con (some («namespace».Short (implode (lit "Call_1"))))
                      [Ident («namespace».Short (implode (lit "v30"))), Ident («namespace».Short (implode (lit "v29"))),
                        Ident («namespace».Short (implode (lit "v28"))),
                        Ident («namespace».Short (implode (lit "v27")))]]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                Let (some (implode (lit "v36")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v38")))])
                  (Mat (Ident («namespace».Short (implode (lit "v36"))))
                    [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                        Let (some (implode (lit "v33")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                                  Ident («namespace».Short (implode (lit "v35")))],
                              Ident («namespace».Short (implode (lit "v37")))])
                          (Mat (Ident («namespace».Short (implode (lit "v33"))))
                            [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v32"))),
                                    Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v34"))),
                                        Ident («namespace».Short (implode (lit "v31")))]])]))])),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                    Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                Let (some (implode (lit "v44")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v46")))])
                  (Mat (Ident («namespace».Short (implode (lit "v44"))))
                    [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                        Let (some (implode (lit "v41")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                                  Ident («namespace».Short (implode (lit "v101")))],
                              Ident («namespace».Short (implode (lit "v45")))])
                          (Mat (Ident («namespace».Short (implode (lit "v41"))))
                            [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_cse_merge_data"))),
                                            Ident («namespace».Short (implode (lit "v43")))],
                                        Ident («namespace».Short (implode (lit "v40")))],
                                    Con (some («namespace».Short (implode (lit "If"))))
                                      [Ident («namespace».Short (implode (lit "v49"))),
                                        Ident («namespace».Short (implode (lit "v48"))),
                                        Ident («namespace».Short (implode (lit "v47"))),
                                        Ident («namespace».Short (implode (lit "v42"))),
                                        Ident («namespace».Short (implode (lit "v39")))]])]))])),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                Let (some (implode (lit "v52")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
                          Ident («namespace».Short (implode (lit "word_cse_empty_data")))],
                      Ident («namespace».Short (implode (lit "v54")))])
                  (Mat (Ident («namespace».Short (implode (lit "v52"))))
                    [(Pcon none [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                            Con (some («namespace».Short (implode (lit "Loop"))))
                              [Ident («namespace».Short (implode (lit "v55"))),
                                Ident («namespace».Short (implode (lit "v50"))),
                                Ident («namespace».Short (implode (lit "v53")))]])])),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                Con none
                  [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                    Con (some («namespace».Short (implode (lit "Alloc"))))
                      [Ident («namespace».Short (implode (lit "v57"))),
                        Ident («namespace».Short (implode (lit "v56")))]]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61")),
                    Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                Let (some (implode (lit "v58")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_invalidate_regs"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v63"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v62"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v61"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v60"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]])
                  (Con none
                    [App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Short (implode (lit "word_cse_recordtypeknowledgeseldefloads_mem_fupd"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  Ident («namespace».Short (implode (lit "balanced_map_empty")))]],
                          Ident («namespace».Short (implode (lit "v58")))],
                      Con (some («namespace».Short (implode (lit "Storeconsts"))))
                        [Ident («namespace».Short (implode (lit "v63"))),
                          Ident («namespace».Short (implode (lit "v62"))),
                          Ident («namespace».Short (implode (lit "v61"))),
                          Ident («namespace».Short (implode (lit "v60"))),
                          Ident («namespace».Short (implode (lit "v59")))]])),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v64"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Raise"))))
                      [Ident («namespace».Short (implode (lit "v64")))]]),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Return_1"))))
                      [Ident («namespace».Short (implode (lit "v66"))),
                        Ident («namespace».Short (implode (lit "v65")))]]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v67"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Break"))))
                      [Ident («namespace».Short (implode (lit "v67")))]]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v68"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Continue"))))
                      [Ident («namespace».Short (implode (lit "v68")))]]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Tick")))) []]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v74")), Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                Let (some (implode (lit "v71")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v73")))])
                  (ast.If
                    (Log Orelse
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v72")))])
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v72"))),
                          Ident («namespace».Short (implode (lit "v73")))]))
                    (Con none
                      [Ident («namespace».Short (implode (lit "v71"))),
                        Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                          [Ident («namespace».Short (implode (lit "v74"))),
                            Ident («namespace».Short (implode (lit "v73"))),
                            Ident («namespace».Short (implode (lit "v72")))]])
                    (Let (some (implode (lit "v70")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_canonicalregs'"))),
                                  Ident («namespace».Short (implode (lit "v73")))],
                              Ident («namespace».Short (implode (lit "v71")))],
                          Ident («namespace».Short (implode (lit "v72")))])
                      (Let (some (implode (lit "v69")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_cse_opcurrheaptonumlist"))),
                                Ident («namespace».Short (implode (lit "v74")))],
                            Ident («namespace».Short (implode (lit "v70")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_cse_add_to_data_aux"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_cse_register_read"))),
                                                Ident («namespace».Short (implode (lit "v71")))],
                                            Ident («namespace».Short (implode (lit "v70")))]],
                                    Ident («namespace».Short (implode (lit "v73")))],
                                Ident («namespace».Short (implode (lit "v69")))],
                            Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                              [Ident («namespace».Short (implode (lit "v74"))),
                                Ident («namespace».Short (implode (lit "v73"))),
                                Ident («namespace».Short (implode (lit "v72")))]]))))),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                Let (some (implode (lit "v75")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                          Ident («namespace».Short (implode (lit "v101")))],
                      Ident («namespace».Short (implode (lit "v77")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_cse_add_to_data_aux"))),
                                  Ident («namespace».Short (implode (lit "v75")))],
                              Ident («namespace».Short (implode (lit "v77")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (IntLit (int_of_num 48)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v76"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "Locvalue"))))
                        [Ident («namespace».Short (implode (lit "v77"))),
                          Ident («namespace».Short (implode (lit "v76")))]])),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v83")), Pvar (implode (lit "v82")), Pvar (implode (lit "v81")),
                    Pvar (implode (lit "v80")), Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                Con none
                  [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                    Con (some («namespace».Short (implode (lit "Install"))))
                      [Ident («namespace».Short (implode (lit "v83"))), Ident («namespace».Short (implode (lit "v82"))),
                        Ident («namespace».Short (implode (lit "v81"))),
                        Ident («namespace».Short (implode (lit "v80"))),
                        Ident («namespace».Short (implode (lit "v79"))),
                        Ident («namespace».Short (implode (lit "v78")))]]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v101"))),
                    Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                      [Ident («namespace».Short (implode (lit "v85"))),
                        Ident («namespace».Short (implode (lit "v84")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v91")), Pvar (implode (lit "v90")), Pvar (implode (lit "v89")),
                    Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86"))],
                Con none
                  [Ident («namespace».Short (implode (lit "word_cse_empty_data"))),
                    Con (some («namespace».Short (implode (lit "Ffi"))))
                      [Ident («namespace».Short (implode (lit "v91"))), Ident («namespace».Short (implode (lit "v90"))),
                        Ident («namespace».Short (implode (lit "v89"))),
                        Ident («namespace».Short (implode (lit "v88"))),
                        Ident («namespace».Short (implode (lit "v87"))),
                        Ident («namespace».Short (implode (lit "v86")))]]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v95")), Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                Let (some (implode (lit "v92")))
                  (ast.If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "word_cse_is_store"))),
                        Ident («namespace».Short (implode (lit "v95")))])
                    (Ident («namespace».Short (implode (lit "v101"))))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                            Ident («namespace».Short (implode (lit "v101")))],
                        Ident («namespace».Short (implode (lit "v94")))]))
                  (Con none
                    [Ident («namespace».Short (implode (lit "v92"))),
                      Con (some («namespace».Short (implode (lit "Shareinst"))))
                        [Ident («namespace».Short (implode (lit "v95"))),
                          Ident («namespace».Short (implode (lit "v94"))),
                          Ident («namespace».Short (implode (lit "v93")))]])),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v100")), Pvar (implode (lit "v99")), Pvar (implode (lit "v98")),
                    Pvar (implode (lit "v97")), Pvar (implode (lit "v96"))],
                Con none
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_cse_invalidate_data"))),
                            Ident («namespace».Short (implode (lit "v101")))],
                        Ident («namespace».Short (implode (lit "v100")))],
                    Con (some («namespace».Short (implode (lit "Ptreq"))))
                      [Ident («namespace».Short (implode (lit "v100"))),
                        Ident («namespace».Short (implode (lit "v99"))),
                        Ident («namespace».Short (implode (lit "v98"))),
                        Ident («namespace».Short (implode (lit "v97"))),
                        Ident («namespace».Short (implode (lit "v96")))]])]))]
    (implode (lit "word_cse_word_cse"))

/- HOL4: from_wordProg_env_59 = write «word_cse_word_cse» word_cse_word_cse_v from_wordProg_env_58 -/
def from_wordProg_env_59 : sem_env v :=
  write (implode (lit "word_cse_word_cse")) word_cse_word_cse_v from_wordProg_env_58

/- HOL4: word_cse_word_common_subexp_elim_v =
  Closure (merge_env from_wordProg_env_59 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Let (SOME «v3»)
       (App Opapp [App Opapp [Var (Short «word_cse_word_cse»); Var (Short «word_cse_empty_data»)]; Var (Short «v4»)])
       (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))])) -/
def word_cse_word_common_subexp_elim_v : v :=
  Closure (merge_env from_wordProg_env_59 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Let (some (implode (lit "v3")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "word_cse_word_cse"))),
              Ident («namespace».Short (implode (lit "word_cse_empty_data")))],
          Ident («namespace».Short (implode (lit "v4")))])
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: from_wordProg_env_60 =
  write «word_cse_word_common_subexp_elim» word_cse_word_common_subexp_elim_v from_wordProg_env_59 -/
def from_wordProg_env_60 : sem_env v :=
  write (implode (lit "word_cse_word_common_subexp_elim")) word_cse_word_common_subexp_elim_v from_wordProg_env_59

/- HOL4: from_wordProg_env_61 =
  write_cons «Recordtypecopy_state» (4,TypeStamp «Recordtypecopy_state» 148 0) from_wordProg_env_60 -/
def from_wordProg_env_61 : sem_env v :=
  write_cons (implode (lit "Recordtypecopy_state")) (4, TypeStamp (implode (lit "Recordtypecopy_state")) 148 0)
    from_wordProg_env_60

/- HOL4: word_copy_recordtypecopy_stateseldefto_eq_v =
  Closure (merge_env from_wordProg_env_61 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def word_copy_recordtypecopy_stateseldefto_eq_v : v :=
  Closure (merge_env from_wordProg_env_61 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: from_wordProg_env_62 =
  write «word_copy_recordtypecopy_stateseldefto_eq» word_copy_recordtypecopy_stateseldefto_eq_v from_wordProg_env_61 -/
def from_wordProg_env_62 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefto_eq")) word_copy_recordtypecopy_stateseldefto_eq_v
    from_wordProg_env_61

/- HOL4: word_copy_recordtypecopy_stateseldeffrom_eq_v =
  Closure (merge_env from_wordProg_env_62 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def word_copy_recordtypecopy_stateseldeffrom_eq_v : v :=
  Closure (merge_env from_wordProg_env_62 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_wordProg_env_63 =
  write «word_copy_recordtypecopy_stateseldeffrom_eq» word_copy_recordtypecopy_stateseldeffrom_eq_v
    from_wordProg_env_62 -/
def from_wordProg_env_63 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq")) word_copy_recordtypecopy_stateseldeffrom_eq_v
    from_wordProg_env_62

/- HOL4: word_copy_recordtypecopy_stateseldefstore_to_eq_v =
  Closure (merge_env from_wordProg_env_63 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def word_copy_recordtypecopy_stateseldefstore_to_eq_v : v :=
  Closure (merge_env from_wordProg_env_63 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_wordProg_env_64 =
  write «word_copy_recordtypecopy_stateseldefstore_to_eq» word_copy_recordtypecopy_stateseldefstore_to_eq_v
    from_wordProg_env_63 -/
def from_wordProg_env_64 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))
    word_copy_recordtypecopy_stateseldefstore_to_eq_v from_wordProg_env_63

/- HOL4: word_copy_recordtypecopy_stateseldefnext_v =
  Closure (merge_env from_wordProg_env_64 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def word_copy_recordtypecopy_stateseldefnext_v : v :=
  Closure (merge_env from_wordProg_env_64 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_wordProg_env_65 =
  write «word_copy_recordtypecopy_stateseldefnext» word_copy_recordtypecopy_stateseldefnext_v from_wordProg_env_64 -/
def from_wordProg_env_65 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefnext")) word_copy_recordtypecopy_stateseldefnext_v
    from_wordProg_env_64

/- HOL4: word_copy_recordtypecopy_stateseldefto_eq_fupd_v =
  Closure (merge_env from_wordProg_env_65 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypecopy_state»))
              [App Opapp [Var (Short «v5»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def word_copy_recordtypecopy_stateseldefto_eq_fupd_v : v :=
  Closure (merge_env from_wordProg_env_65 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_66 =
  write «word_copy_recordtypecopy_stateseldefto_eq_fupd» word_copy_recordtypecopy_stateseldefto_eq_fupd_v
    from_wordProg_env_65 -/
def from_wordProg_env_66 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefto_eq_fupd"))
    word_copy_recordtypecopy_stateseldefto_eq_fupd_v from_wordProg_env_65

/- HOL4: word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v =
  Closure (merge_env from_wordProg_env_66 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypecopy_state»))
              [Var (Short «v4»); App Opapp [Var (Short «v5»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v : v :=
  Closure (merge_env from_wordProg_env_66 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_67 =
  write «word_copy_recordtypecopy_stateseldeffrom_eq_fupd» word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v
    from_wordProg_env_66 -/
def from_wordProg_env_67 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq_fupd"))
    word_copy_recordtypecopy_stateseldeffrom_eq_fupd_v from_wordProg_env_66

/- HOL4: word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v =
  Closure (merge_env from_wordProg_env_67 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypecopy_state»))
              [Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v : v :=
  Closure (merge_env from_wordProg_env_67 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_wordProg_env_68 =
  write «word_copy_recordtypecopy_stateseldefstore_to_eq_fupd» word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v
    from_wordProg_env_67 -/
def from_wordProg_env_68 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq_fupd"))
    word_copy_recordtypecopy_stateseldefstore_to_eq_fupd_v from_wordProg_env_67

/- HOL4: word_copy_recordtypecopy_stateseldefnext_fupd_v =
  Closure (merge_env from_wordProg_env_68 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Short «Recordtypecopy_state»)) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypecopy_state»))
              [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v5»); Var (Short «v1»)]])])) -/
def word_copy_recordtypecopy_stateseldefnext_fupd_v : v :=
  Closure (merge_env from_wordProg_env_68 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_wordProg_env_69 =
  write «word_copy_recordtypecopy_stateseldefnext_fupd» word_copy_recordtypecopy_stateseldefnext_fupd_v
    from_wordProg_env_68 -/
def from_wordProg_env_69 : sem_env v :=
  write (implode (lit "word_copy_recordtypecopy_stateseldefnext_fupd")) word_copy_recordtypecopy_stateseldefnext_fupd_v
    from_wordProg_env_68

/- HOL4: word_copy_lookup_eq_v =
  Closure (merge_env from_wordProg_env_69 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]])
          [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)];
                  App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]])
              [(Pcon (SOME (Short «None»)) [],Var (Short «v4»));
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])])) -/
def word_copy_lookup_eq_v : v :=
  Closure (merge_env from_wordProg_env_69 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v4")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                Ident («namespace».Short (implode (lit "v3")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v4")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                      Ident («namespace».Short (implode (lit "v3")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "v4")))),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Ident («namespace».Short (implode (lit "v1"))))])]))

/- HOL4: from_wordProg_env_70 = write «word_copy_lookup_eq» word_copy_lookup_eq_v from_wordProg_env_69 -/
def from_wordProg_env_70 : sem_env v :=
  write (implode (lit "word_copy_lookup_eq")) word_copy_lookup_eq_v from_wordProg_env_69

/- HOL4: reg_alloc_is_alloc_var_v =
  Closure (merge_env from_wordProg_env_70 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 4)]; Lit (IntLit 1)]) -/
def reg_alloc_is_alloc_var_v : v :=
  Closure (merge_env from_wordProg_env_70 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
        Lit (IntLit (int_of_num 1))])

/- HOL4: from_wordProg_env_71 = write «reg_alloc_is_alloc_var» reg_alloc_is_alloc_var_v from_wordProg_env_70 -/
def from_wordProg_env_71 : sem_env v :=
  write (implode (lit "reg_alloc_is_alloc_var")) reg_alloc_is_alloc_var_v from_wordProg_env_70

/- HOL4: word_copy_set_eq_v =
  Closure (merge_env from_wordProg_env_71 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (If
             (Log Andalso (App Opapp [Var (Short «reg_alloc_is_alloc_var»); Var (Short «v4»)])
                (App Opapp [Var (Short «reg_alloc_is_alloc_var»); Var (Short «v5»)]))
             (Mat
                (Mat
                   (App Opapp
                      [App Opapp [Var (Short «sptree_lookup»); Var (Short «v5»)];
                       App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]])
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     If
                       (App Equality
                          [App Opapp
                             [App Opapp [Var (Short «sptree_lookup»); Var (Short «v1»)];
                              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]];
                           Con (SOME (Short «None»)) []]) (Con (SOME (Short «None»)) [])
                       (Con (SOME (Short «Some»)) [Var (Short «v1»)]))])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Short «Recordtypecopy_state»))
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)];
                           App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)];
                              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                           App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]]];
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Short «sptree_insert_1»);
                              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                           Var (Short «v4»)];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]];
                     App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v3»)];
                     App (Arith Add IntT)
                       [App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)];
                        Lit (IntLit 1)]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                  Con (SOME (Short «Recordtypecopy_state»))
                    [App Opapp
                       [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)]; Var (Short «v2»)];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]];
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v4»)];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]];
                     App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v3»)];
                     App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]])])
             (Var (Short «v3»))))) -/
def word_copy_set_eq_v : v :=
  Closure (merge_env from_wordProg_env_71 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (ast.If
          (Log Andalso
            (App Opapp
              [Ident («namespace».Short (implode (lit "reg_alloc_is_alloc_var"))),
                Ident («namespace».Short (implode (lit "v4")))])
            (App Opapp
              [Ident («namespace».Short (implode (lit "reg_alloc_is_alloc_var"))),
                Ident («namespace».Short (implode (lit "v5")))]))
          (Mat
            (Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                      Ident («namespace».Short (implode (lit "v3")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  ast.If
                    (App Equality
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (Con (some («namespace».Short (implode (lit "None")))) [])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v1")))]))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                    Ident («namespace».Short (implode (lit "v3")))]],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                                Ident («namespace».Short (implode (lit "v3")))]]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                    Ident («namespace».Short (implode (lit "v3")))]],
                            Ident («namespace».Short (implode (lit "v4")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    App (Arith ast.Add IntT)
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Lit (IntLit (int_of_num 1))]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v4")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                        Ident («namespace».Short (implode (lit "v3")))]])])
          (Ident («namespace».Short (implode (lit "v3")))))))

/- HOL4: from_wordProg_env_72 = write «word_copy_set_eq» word_copy_set_eq_v from_wordProg_env_71 -/
def from_wordProg_env_72 : sem_env v :=
  write (implode (lit "word_copy_set_eq")) word_copy_set_eq_v from_wordProg_env_71

/- HOL4: ∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
    WORD_COPY_COPY_STATE_TYPE (copy_state x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Recordtypecopy_state» 148 0)) [v1_1; v1_2; v1_3; v1_4] ∧
      SPTREE_SPT_TYPE NUM x_4_x1_1_ v1_1 ∧ SPTREE_SPT_TYPE NUM x_3_x1_2_ v1_2 ∧
      LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) x_2_x1_3_ v1_3 ∧ NUM x_1_x1_4_ v1_4 -/
def WORD_COPY_COPY_STATE_TYPE : word_copy.copy_state → semanticPrimitives.v → Prop
  | .mk x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Recordtypecopy_state")) 148 0)) [v1_1, v1_2, v1_3, v1_4] ∧
        SPTREE_SPT_TYPE NUM x_4_x1_1_ v1_1 ∧
        SPTREE_SPT_TYPE NUM x_3_x1_2_ v1_2 ∧
        LIST_TYPE (PAIR_TYPE STACKLANG_STORE_NAME_TYPE NUM) x_2_x1_3_ v1_3 ∧
        NUM x_1_x1_4_ v1_4


/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def word_copy_empty_eq_v : v := (HOL.Aux.specPick fun x => WORD_COPY_COPY_STATE_TYPE empty_eq x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_wordProg_env_72 (merge_env reg_allocProg_env_149 init_env))
          (Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
            [Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
              [Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))]) →
          refs' = [])).val

/- HOL4: from_wordProg_env_73 = write «word_copy_empty_eq» word_copy_empty_eq_v from_wordProg_env_72 -/
def from_wordProg_env_73 : sem_env v :=
  write (implode (lit "word_copy_empty_eq")) word_copy_empty_eq_v from_wordProg_env_72

/- HOL4: word_copy_remove_eq_v =
  Closure (merge_env from_wordProg_env_73 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v2»)]])
          [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «word_copy_empty_eq»))])) -/
def word_copy_remove_eq_v : v :=
  Closure (merge_env from_wordProg_env_73 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v3")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                Ident («namespace».Short (implode (lit "v2")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "word_copy_empty_eq"))))]))

/- HOL4: from_wordProg_env_74 = write «word_copy_remove_eq» word_copy_remove_eq_v from_wordProg_env_73 -/
def from_wordProg_env_74 : sem_env v :=
  write (implode (lit "word_copy_remove_eq")) word_copy_remove_eq_v from_wordProg_env_73

/- HOL4: word_copy_copy_prop_move_v =
  Recclosure (merge_env from_wordProg_env_74 (merge_env reg_allocProg_env_149 init_env))
    [(«word_copy_copy_prop_move»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v11»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
             Mat (Var (Short «v9»))
               [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                 Let (SOME «v5»)
                   (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v11»)]; Var (Short «v6»)])
                   (Let (SOME «v4»)
                      (App Opapp
                         [App Opapp [Var (Short «word_copy_copy_prop_move»); Var (Short «v8»)]; Var (Short «v11»)])
                      (Mat (Var (Short «v4»))
                         [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                           Let (SOME «v1»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [Var (Short «word_copy_set_eq»);
                                       App Opapp
                                         [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v2»)];
                                          Var (Short «v7»)]]; Var (Short «v7»)]; Var (Short «v6»)])
                             (Con NONE
                                [Con (SOME (Short «::»))
                                   [Con NONE [Var (Short «v7»); Var (Short «v5»)]; Var (Short «v3»)]; Var (Short «v1»)]))])))])]))]
    «word_copy_copy_prop_move» -/
def word_copy_copy_prop_move_v : v :=
  Recclosure (merge_env from_wordProg_env_74 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_copy_copy_prop_move"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v11")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                Mat (Ident («namespace».Short (implode (lit "v9"))))
                  [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                      Let (some (implode (lit "v5")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Let (some (implode (lit "v4")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_copy_prop_move"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v11")))])
                          (Mat (Ident («namespace».Short (implode (lit "v4"))))
                            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                Let (some (implode (lit "v1")))
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_copy_set_eq"))),
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v6")))])
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v1")))]))])))])]))]
    (implode (lit "word_copy_copy_prop_move"))

/- HOL4: from_wordProg_env_75 = write «word_copy_copy_prop_move» word_copy_copy_prop_move_v from_wordProg_env_74 -/
def from_wordProg_env_75 : sem_env v :=
  write (implode (lit "word_copy_copy_prop_move")) word_copy_copy_prop_move_v from_wordProg_env_74

/- HOL4: word_copy_lookup_eq_imm_v =
  Closure (merge_env from_wordProg_env_75 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
            Con (SOME (Short «Reg_1»))
              [App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v3»)]; Var (Short «v1»)]]);
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Var (Short «v4»))])) -/
def word_copy_lookup_eq_imm_v : v :=
  Closure (merge_env from_wordProg_env_75 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Reg_1"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v1")))]]),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            Ident («namespace».Short (implode (lit "v4"))))]))

/- HOL4: from_wordProg_env_76 = write «word_copy_lookup_eq_imm» word_copy_lookup_eq_imm_v from_wordProg_env_75 -/
def from_wordProg_env_76 : sem_env v :=
  write (implode (lit "word_copy_lookup_eq_imm")) word_copy_lookup_eq_imm_v from_wordProg_env_75

/- HOL4: word_copy_remove_eqs_v =
  Recclosure (merge_env from_wordProg_env_76 (merge_env reg_allocProg_env_149 init_env))
    [(«word_copy_remove_eqs»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «word_copy_remove_eqs»);
                   App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v3»)]; Var (Short «v2»)]];
                Var (Short «v1»)])]))] «word_copy_remove_eqs» -/
def word_copy_remove_eqs_v : v :=
  Recclosure (merge_env from_wordProg_env_76 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_copy_remove_eqs"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "word_copy_remove_eqs"))

/- HOL4: from_wordProg_env_77 = write «word_copy_remove_eqs» word_copy_remove_eqs_v from_wordProg_env_76 -/
def from_wordProg_env_77 : sem_env v :=
  write (implode (lit "word_copy_remove_eqs")) word_copy_remove_eqs_v from_wordProg_env_76

/- HOL4: word_copy_copy_prop_inst_v =
  Closure (merge_env from_wordProg_env_77 (merge_env reg_allocProg_env_149 init_env)) «v143»
    (Fun «v144»
       (Mat (Var (Short «v143»))
          [(Pcon (SOME (Short «Skip»)) [],Con NONE [Con (SOME (Short «Skip_1»)) []; Var (Short «v144»)]);
           (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
            Con NONE
              [Con (SOME (Short «Inst_1»)) [Con (SOME (Short «Const_1»)) [Var (Short «v2»); Var (Short «v1»)]];
               App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v2»)]]);
           (Pcon (SOME (Short «Arith»)) [Pvar «v77»],
            Mat (Var (Short «v77»))
              [(Pcon (SOME (Short «Binop»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                Let (SOME «v6»)
                  (App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v9»)])
                  (Let (SOME «v5»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v8»)])
                     (Let (SOME «v4»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq_imm»); Var (Short «v144»)]; Var (Short «v7»)])
                        (Let (SOME «v3»)
                           (If (App Equality [Var (Short «v4»); Con (SOME (Short «Reg_1»)) [Var (Short «v9»)]])
                              (Var (Short «v7»)) (Var (Short «v4»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Binop»))
                                       [Var (Short «v10»); Var (Short «v9»); Var (Short «v5»); Var (Short «v3»)]]];
                               Var (Short «v6»)])))));
               (Pcon (SOME (Short «Shift_1»)) [Pvar «v18»; Pvar «v17»; Pvar «v16»; Pvar «v15»],
                Let (SOME «v14»)
                  (App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v17»)])
                  (Let (SOME «v13»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v16»)])
                     (Let (SOME «v12»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq_imm»); Var (Short «v144»)]; Var (Short «v15»)])
                        (Let (SOME «v11»)
                           (If (App Equality [Var (Short «v12»); Con (SOME (Short «Reg_1»)) [Var (Short «v17»)]])
                              (Var (Short «v15»)) (Var (Short «v12»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Shift_1»))
                                       [Var (Short «v18»); Var (Short «v17»); Var (Short «v13»); Var (Short «v11»)]]];
                               Var (Short «v14»)])))));
               (Pcon (SOME (Short «Div_1»)) [Pvar «v23»; Pvar «v22»; Pvar «v21»],
                Let (SOME «v20»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v22»)])
                  (Let (SOME «v19»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v21»)])
                     (Con NONE
                        [Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Div_1»)) [Var (Short «v23»); Var (Short «v20»); Var (Short «v19»)]]];
                         App Opapp
                           [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v23»)]])));
               (Pcon (SOME (Short «Longmul»)) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                Let (SOME «v25»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v27»)])
                  (Let (SOME «v24»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v26»)])
                     (Con NONE
                        [Con (SOME (Short «Inst_1»))
                           [Con (SOME (Short «Arith»))
                              [Con (SOME (Short «Longmul»))
                                 [Var (Short «v29»); Var (Short «v28»); Var (Short «v27»); Var (Short «v26»)]]];
                         App Opapp
                           [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                            Con (SOME (Short «::»))
                              [Var (Short «v29»);
                               Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]]]])));
               (Pcon (SOME (Short «Longdiv»)) [Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
                Let (SOME «v32»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v35»)])
                  (Let (SOME «v31»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v34»)])
                     (Let (SOME «v30»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v33»)])
                        (Con NONE
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Longdiv»))
                                    [Var (Short «v37»); Var (Short «v36»); Var (Short «v32»); Var (Short «v31»);
                                     Var (Short «v30»)]]];
                            App Opapp
                              [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                               Con (SOME (Short «::»))
                                 [Var (Short «v36»);
                                  Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]]]]))));
               (Pcon (SOME (Short «Addcarry»)) [Pvar «v45»; Pvar «v44»; Pvar «v43»; Pvar «v42»],
                Let (SOME «v41»)
                  (App Opapp
                     [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v45»); Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]]])
                  (Let (SOME «v40»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v44»)])
                     (Let (SOME «v39»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v43»)])
                        (Let (SOME «v38»)
                           (If (App (Test Equal IntT) [Var (Short «v39»); Var (Short «v45»)]) (Var (Short «v43»))
                              (Var (Short «v39»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Addcarry»))
                                       [Var (Short «v45»); Var (Short «v40»); Var (Short «v38»); Var (Short «v42»)]]];
                               Var (Short «v41»)])))));
               (Pcon (SOME (Short «Addoverflow»)) [Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»],
                Let (SOME «v49»)
                  (App Opapp
                     [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v53»); Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]]])
                  (Let (SOME «v48»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v52»)])
                     (Let (SOME «v47»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v51»)])
                        (Let (SOME «v46»)
                           (If (App (Test Equal IntT) [Var (Short «v47»); Var (Short «v53»)]) (Var (Short «v51»))
                              (Var (Short «v47»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Addoverflow»))
                                       [Var (Short «v53»); Var (Short «v48»); Var (Short «v46»); Var (Short «v50»)]]];
                               Var (Short «v49»)])))));
               (Pcon (SOME (Short «Suboverflow»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
                Let (SOME «v57»)
                  (App Opapp
                     [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v61»); Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]]])
                  (Let (SOME «v56»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v60»)])
                     (Let (SOME «v55»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v59»)])
                        (Let (SOME «v54»)
                           (If (App (Test Equal IntT) [Var (Short «v55»); Var (Short «v61»)]) (Var (Short «v59»))
                              (Var (Short «v55»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Suboverflow»))
                                       [Var (Short «v61»); Var (Short «v56»); Var (Short «v54»); Var (Short «v58»)]]];
                               Var (Short «v57»)])))));
               (Pcon (SOME (Short «Imul»)) [Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»],
                Let (SOME «v65»)
                  (App Opapp
                     [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v69»); Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]]])
                  (Let (SOME «v64»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v68»)])
                     (Let (SOME «v63»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v67»)])
                        (Let (SOME «v62»)
                           (If (App (Test Equal IntT) [Var (Short «v63»); Var (Short «v69»)]) (Var (Short «v67»))
                              (Var (Short «v63»)))
                           (Con NONE
                              [Con (SOME (Short «Inst_1»))
                                 [Con (SOME (Short «Arith»))
                                    [Con (SOME (Short «Imul»))
                                       [Var (Short «v69»); Var (Short «v64»); Var (Short «v62»); Var (Short «v66»)]]];
                               Var (Short «v65»)])))));
               (Pcon (SOME (Short «Idiv»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»; Pvar «v73»],
                Let (SOME «v72»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v74»)])
                  (Let (SOME «v71»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v73»)])
                     (Let (SOME «v70»)
                        (If (App (Test Equal IntT) [Var (Short «v71»); Var (Short «v75»)]) (Var (Short «v73»))
                           (Var (Short «v71»)))
                        (Con NONE
                           [Con (SOME (Short «Inst_1»))
                              [Con (SOME (Short «Arith»))
                                 [Con (SOME (Short «Idiv»))
                                    [Var (Short «v76»); Var (Short «v75»); Var (Short «v72»); Var (Short «v70»)]]];
                            App Opapp
                              [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                               Con (SOME (Short «::»))
                                 [Var (Short «v75»);
                                  Con (SOME (Short «::»)) [Var (Short «v76»); Con (SOME (Short «[]»)) []]]]]))))]);
           (Pcon (SOME (Short «Mem»)) [Pvar «v94»; Pvar «v93»; Pvar «v92»],
            Mat (Var (Short «v92»))
              [(Pcon (SOME (Short «Addr»)) [Pvar «v91»; Pvar «v90»],
                Mat (Var (Short «v94»))
                  [(Pcon (SOME (Short «Load»)) [],
                    Let (SOME «v78»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Con NONE
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Load»)) []; Var (Short «v93»);
                                Con (SOME (Short «Addr»)) [Var (Short «v78»); Var (Short «v90»)]]];
                          App Opapp
                            [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v93»)]]));
                   (Pcon (SOME (Short «Load8»)) [],
                    Let (SOME «v79»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Con NONE
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Load8»)) []; Var (Short «v93»);
                                Con (SOME (Short «Addr»)) [Var (Short «v79»); Var (Short «v90»)]]];
                          App Opapp
                            [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v93»)]]));
                   (Pcon (SOME (Short «Load16»)) [],
                    Let (SOME «v80»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Con NONE
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Load16»)) []; Var (Short «v93»);
                                Con (SOME (Short «Addr»)) [Var (Short «v80»); Var (Short «v90»)]]];
                          App Opapp
                            [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v93»)]]));
                   (Pcon (SOME (Short «Load32»)) [],
                    Let (SOME «v81»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Con NONE
                         [Con (SOME (Short «Inst_1»))
                            [Con (SOME (Short «Mem»))
                               [Con (SOME (Short «Load32»)) []; Var (Short «v93»);
                                Con (SOME (Short «Addr»)) [Var (Short «v81»); Var (Short «v90»)]]];
                          App Opapp
                            [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v93»)]]));
                   (Pcon (SOME (Short «Store»)) [],
                    Let (SOME «v83»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Let (SOME «v82»)
                         (App Opapp
                            [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v93»)])
                         (Con NONE
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store»)) []; Var (Short «v82»);
                                   Con (SOME (Short «Addr»)) [Var (Short «v83»); Var (Short «v90»)]]];
                             Var (Short «v144»)])));
                   (Pcon (SOME (Short «Store8»)) [],
                    Let (SOME «v85»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Let (SOME «v84»)
                         (App Opapp
                            [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v93»)])
                         (Con NONE
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store8»)) []; Var (Short «v84»);
                                   Con (SOME (Short «Addr»)) [Var (Short «v85»); Var (Short «v90»)]]];
                             Var (Short «v144»)])));
                   (Pcon (SOME (Short «Store16»)) [],
                    Let (SOME «v87»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Let (SOME «v86»)
                         (App Opapp
                            [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v93»)])
                         (Con NONE
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store16»)) []; Var (Short «v86»);
                                   Con (SOME (Short «Addr»)) [Var (Short «v87»); Var (Short «v90»)]]];
                             Var (Short «v144»)])));
                   (Pcon (SOME (Short «Store32»)) [],
                    Let (SOME «v89»)
                      (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v91»)])
                      (Let (SOME «v88»)
                         (App Opapp
                            [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v93»)])
                         (Con NONE
                            [Con (SOME (Short «Inst_1»))
                               [Con (SOME (Short «Mem»))
                                  [Con (SOME (Short «Store32»)) []; Var (Short «v88»);
                                   Con (SOME (Short «Addr»)) [Var (Short «v89»); Var (Short «v90»)]]];
                             Var (Short «v144»)])))])]);
           (Pcon (SOME (Short «Fp»)) [Pvar «v142»],
            Mat (Var (Short «v142»))
              [(Pcon (SOME (Short «Fpless»)) [Pvar «v97»; Pvar «v96»; Pvar «v95»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpless»)) [Var (Short «v97»); Var (Short «v96»); Var (Short «v95»)]]];
                   App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v97»)]]);
               (Pcon (SOME (Short «Fplessequal»)) [Pvar «v100»; Pvar «v99»; Pvar «v98»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fplessequal»)) [Var (Short «v100»); Var (Short «v99»); Var (Short «v98»)]]];
                   App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v100»)]]);
               (Pcon (SOME (Short «Fpequal»)) [Pvar «v103»; Pvar «v102»; Pvar «v101»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpequal»)) [Var (Short «v103»); Var (Short «v102»); Var (Short «v101»)]]];
                   App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v144»)]; Var (Short «v103»)]]);
               (Pcon (SOME (Short «Fpabs»)) [Pvar «v105»; Pvar «v104»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpabs»)) [Var (Short «v105»); Var (Short «v104»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpneg»)) [Pvar «v107»; Pvar «v106»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpneg»)) [Var (Short «v107»); Var (Short «v106»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v109»; Pvar «v108»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpsqrt»)) [Var (Short «v109»); Var (Short «v108»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpadd»)) [Pvar «v112»; Pvar «v111»; Pvar «v110»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpadd»)) [Var (Short «v112»); Var (Short «v111»); Var (Short «v110»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpsub»)) [Pvar «v115»; Pvar «v114»; Pvar «v113»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpsub»)) [Var (Short «v115»); Var (Short «v114»); Var (Short «v113»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpmul»)) [Pvar «v118»; Pvar «v117»; Pvar «v116»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpmul»)) [Var (Short «v118»); Var (Short «v117»); Var (Short «v116»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpdiv»)) [Pvar «v121»; Pvar «v120»; Pvar «v119»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpdiv»)) [Var (Short «v121»); Var (Short «v120»); Var (Short «v119»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpfma»)) [Pvar «v124»; Pvar «v123»; Pvar «v122»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpfma»)) [Var (Short «v124»); Var (Short «v123»); Var (Short «v122»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpmov»)) [Pvar «v126»; Pvar «v125»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpmov»)) [Var (Short «v126»); Var (Short «v125»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v129»; Pvar «v128»; Pvar «v127»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»))
                        [Con (SOME (Short «Fpmovtoreg»)) [Var (Short «v129»); Var (Short «v128»); Var (Short «v127»)]]];
                   App Opapp
                     [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v144»)];
                      Con (SOME (Short «::»))
                        [Var (Short «v129»); Con (SOME (Short «::»)) [Var (Short «v128»); Con (SOME (Short «[]»)) []]]]]);
               (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v137»; Pvar «v136»; Pvar «v135»],
                Let (SOME «v134»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v136»)])
                  (Let (SOME «v133»)
                     (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v144»)]; Var (Short «v135»)])
                     (Let (SOME «v132»)
                        (If (App (Test Equal IntT) [Var (Short «v134»); Var (Short «v133»)])
                           (Con NONE [Var (Short «v136»); Var (Short «v135»)])
                           (Con NONE [Var (Short «v134»); Var (Short «v133»)]))
                        (Mat (Var (Short «v132»))
                           [(Pcon NONE [Pvar «v131»; Pvar «v130»],
                             Con NONE
                               [Con (SOME (Short «Inst_1»))
                                  [Con (SOME (Short «Fp»))
                                     [Con (SOME (Short «Fpmovfromreg»))
                                        [Var (Short «v137»); Var (Short «v131»); Var (Short «v130»)]]];
                                Var (Short «v144»)])]))));
               (Pcon (SOME (Short «Fptoint»)) [Pvar «v139»; Pvar «v138»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fptoint»)) [Var (Short «v139»); Var (Short «v138»)]]];
                   Var (Short «v144»)]);
               (Pcon (SOME (Short «Fpfromint»)) [Pvar «v141»; Pvar «v140»],
                Con NONE
                  [Con (SOME (Short «Inst_1»))
                     [Con (SOME (Short «Fp»)) [Con (SOME (Short «Fpfromint»)) [Var (Short «v141»); Var (Short «v140»)]]];
                   Var (Short «v144»)])])])) -/
def word_copy_copy_prop_inst_v : v :=
  Closure (merge_env from_wordProg_env_77 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v143"))
    (Fun (implode (lit "v144"))
      (Mat (Ident («namespace».Short (implode (lit "v143"))))
        [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                Ident («namespace».Short (implode (lit "v144")))]),
          (Pcon (some («namespace».Short (implode (lit "Const_1"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con none
              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                  [Con (some («namespace».Short (implode (lit "Const_1"))))
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                        Ident («namespace».Short (implode (lit "v144")))],
                    Ident («namespace».Short (implode (lit "v2")))]]),
          (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v77"))],
            Mat (Ident («namespace».Short (implode (lit "v77"))))
              [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                      Pvar (implode (lit "v7"))],
                  Let (some (implode (lit "v6")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (Let (some (implode (lit "v5")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq_imm"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v7")))])
                        (Let (some (implode (lit "v3")))
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                  [Ident («namespace».Short (implode (lit "v9")))]])
                            (Ident («namespace».Short (implode (lit "v7"))))
                            (Ident («namespace».Short (implode (lit "v4")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Ident («namespace».Short (implode (lit "v10"))),
                                          Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v3")))]]],
                              Ident («namespace».Short (implode (lit "v6")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16")),
                      Pvar (implode (lit "v15"))],
                  Let (some (implode (lit "v14")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v17")))])
                    (Let (some (implode (lit "v13")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v16")))])
                      (Let (some (implode (lit "v12")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq_imm"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v15")))])
                        (Let (some (implode (lit "v11")))
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v12"))),
                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                  [Ident («namespace».Short (implode (lit "v17")))]])
                            (Ident («namespace».Short (implode (lit "v15"))))
                            (Ident («namespace».Short (implode (lit "v12")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Shift_1"))))
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          Ident («namespace».Short (implode (lit "v17"))),
                                          Ident («namespace».Short (implode (lit "v13"))),
                                          Ident («namespace».Short (implode (lit "v11")))]]],
                              Ident («namespace».Short (implode (lit "v14")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                    [Pvar (implode (lit "v23")), Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  Let (some (implode (lit "v20")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v22")))])
                    (Let (some (implode (lit "v19")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v21")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Div_1"))))
                                    [Ident («namespace».Short (implode (lit "v23"))),
                                      Ident («namespace».Short (implode (lit "v20"))),
                                      Ident («namespace».Short (implode (lit "v19")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v23")))]]))),
                (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                      Pvar (implode (lit "v26"))],
                  Let (some (implode (lit "v25")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v27")))])
                    (Let (some (implode (lit "v24")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v26")))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Inst_1"))))
                            [Con (some («namespace».Short (implode (lit "Arith"))))
                                [Con (some («namespace».Short (implode (lit "Longmul"))))
                                    [Ident («namespace».Short (implode (lit "v29"))),
                                      Ident («namespace».Short (implode (lit "v28"))),
                                      Ident («namespace».Short (implode (lit "v27"))),
                                      Ident («namespace».Short (implode (lit "v26")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v29"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v28"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))),
                (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35")),
                      Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                  Let (some (implode (lit "v32")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v35")))])
                    (Let (some (implode (lit "v31")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v34")))])
                      (Let (some (implode (lit "v30")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v33")))])
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Longdiv"))))
                                      [Ident («namespace».Short (implode (lit "v37"))),
                                        Ident («namespace».Short (implode (lit "v36"))),
                                        Ident («namespace».Short (implode (lit "v32"))),
                                        Ident («namespace».Short (implode (lit "v31"))),
                                        Ident («namespace».Short (implode (lit "v30")))]]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v36"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v37"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))),
                (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                    [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
                      Pvar (implode (lit "v42"))],
                  Let (some (implode (lit "v41")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v45"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v42"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Let (some (implode (lit "v40")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v44")))])
                      (Let (some (implode (lit "v39")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v43")))])
                        (Let (some (implode (lit "v38")))
                          (ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v39"))),
                                Ident («namespace».Short (implode (lit "v45")))])
                            (Ident («namespace».Short (implode (lit "v43"))))
                            (Ident («namespace».Short (implode (lit "v39")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Addcarry"))))
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v38"))),
                                          Ident («namespace».Short (implode (lit "v42")))]]],
                              Ident («namespace».Short (implode (lit "v41")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                    [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51")),
                      Pvar (implode (lit "v50"))],
                  Let (some (implode (lit "v49")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v53"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v50"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Let (some (implode (lit "v48")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v52")))])
                      (Let (some (implode (lit "v47")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v51")))])
                        (Let (some (implode (lit "v46")))
                          (ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v47"))),
                                Ident («namespace».Short (implode (lit "v53")))])
                            (Ident («namespace».Short (implode (lit "v51"))))
                            (Ident («namespace».Short (implode (lit "v47")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Addoverflow"))))
                                        [Ident («namespace».Short (implode (lit "v53"))),
                                          Ident («namespace».Short (implode (lit "v48"))),
                                          Ident («namespace».Short (implode (lit "v46"))),
                                          Ident («namespace».Short (implode (lit "v50")))]]],
                              Ident («namespace».Short (implode (lit "v49")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
                      Pvar (implode (lit "v58"))],
                  Let (some (implode (lit "v57")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v61"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v58"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Let (some (implode (lit "v56")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v60")))])
                      (Let (some (implode (lit "v55")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v59")))])
                        (Let (some (implode (lit "v54")))
                          (ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v55"))),
                                Ident («namespace».Short (implode (lit "v61")))])
                            (Ident («namespace».Short (implode (lit "v59"))))
                            (Ident («namespace».Short (implode (lit "v55")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Suboverflow"))))
                                        [Ident («namespace».Short (implode (lit "v61"))),
                                          Ident («namespace».Short (implode (lit "v56"))),
                                          Ident («namespace».Short (implode (lit "v54"))),
                                          Ident («namespace».Short (implode (lit "v58")))]]],
                              Ident («namespace».Short (implode (lit "v57")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Imul"))))
                    [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67")),
                      Pvar (implode (lit "v66"))],
                  Let (some (implode (lit "v65")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v69"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v66"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (Let (some (implode (lit "v64")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v68")))])
                      (Let (some (implode (lit "v63")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v144")))],
                            Ident («namespace».Short (implode (lit "v67")))])
                        (Let (some (implode (lit "v62")))
                          (ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v63"))),
                                Ident («namespace».Short (implode (lit "v69")))])
                            (Ident («namespace».Short (implode (lit "v67"))))
                            (Ident («namespace».Short (implode (lit "v63")))))
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Imul"))))
                                        [Ident («namespace».Short (implode (lit "v69"))),
                                          Ident («namespace».Short (implode (lit "v64"))),
                                          Ident («namespace».Short (implode (lit "v62"))),
                                          Ident («namespace».Short (implode (lit "v66")))]]],
                              Ident («namespace».Short (implode (lit "v65")))]))))),
                (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                    [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74")),
                      Pvar (implode (lit "v73"))],
                  Let (some (implode (lit "v72")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v74")))])
                    (Let (some (implode (lit "v71")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v73")))])
                      (Let (some (implode (lit "v70")))
                        (ast.If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v71"))),
                              Ident («namespace».Short (implode (lit "v75")))])
                          (Ident («namespace».Short (implode (lit "v73"))))
                          (Ident («namespace».Short (implode (lit "v71")))))
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Inst_1"))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Idiv"))))
                                      [Ident («namespace».Short (implode (lit "v76"))),
                                        Ident («namespace».Short (implode (lit "v75"))),
                                        Ident («namespace».Short (implode (lit "v72"))),
                                        Ident («namespace».Short (implode (lit "v70")))]]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v75"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v76"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))]),
          (Pcon (some («namespace».Short (implode (lit "Mem"))))
              [Pvar (implode (lit "v94")), Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
            Mat (Ident («namespace».Short (implode (lit "v92"))))
              [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                    [Pvar (implode (lit "v91")), Pvar (implode (lit "v90"))],
                  Mat (Ident («namespace».Short (implode (lit "v94"))))
                    [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                        Let (some (implode (lit "v78")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load")))) [],
                                      Ident («namespace».Short (implode (lit "v93"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v78"))),
                                          Ident («namespace».Short (implode (lit "v90")))]]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                      Ident («namespace».Short (implode (lit "v144")))],
                                  Ident («namespace».Short (implode (lit "v93")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                        Let (some (implode (lit "v79")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load8")))) [],
                                      Ident («namespace».Short (implode (lit "v93"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v79"))),
                                          Ident («namespace».Short (implode (lit "v90")))]]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                      Ident («namespace».Short (implode (lit "v144")))],
                                  Ident («namespace».Short (implode (lit "v93")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                        Let (some (implode (lit "v80")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load16")))) [],
                                      Ident («namespace».Short (implode (lit "v93"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v80"))),
                                          Ident («namespace».Short (implode (lit "v90")))]]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                      Ident («namespace».Short (implode (lit "v144")))],
                                  Ident («namespace».Short (implode (lit "v93")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                        Let (some (implode (lit "v81")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Con none
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Mem"))))
                                    [Con (some («namespace».Short (implode (lit "Load32")))) [],
                                      Ident («namespace».Short (implode (lit "v93"))),
                                      Con (some («namespace».Short (implode (lit "Addr"))))
                                        [Ident («namespace».Short (implode (lit "v81"))),
                                          Ident («namespace».Short (implode (lit "v90")))]]],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                      Ident («namespace».Short (implode (lit "v144")))],
                                  Ident («namespace».Short (implode (lit "v93")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                        Let (some (implode (lit "v83")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Let (some (implode (lit "v82")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Ident («namespace».Short (implode (lit "v93")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store")))) [],
                                        Ident («namespace».Short (implode (lit "v82"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v83"))),
                                            Ident («namespace».Short (implode (lit "v90")))]]],
                                Ident («namespace».Short (implode (lit "v144")))]))),
                      (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                        Let (some (implode (lit "v85")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Let (some (implode (lit "v84")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Ident («namespace».Short (implode (lit "v93")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store8")))) [],
                                        Ident («namespace».Short (implode (lit "v84"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v85"))),
                                            Ident («namespace».Short (implode (lit "v90")))]]],
                                Ident («namespace».Short (implode (lit "v144")))]))),
                      (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                        Let (some (implode (lit "v87")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Let (some (implode (lit "v86")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Ident («namespace».Short (implode (lit "v93")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store16")))) [],
                                        Ident («namespace».Short (implode (lit "v86"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v87"))),
                                            Ident («namespace».Short (implode (lit "v90")))]]],
                                Ident («namespace».Short (implode (lit "v144")))]))),
                      (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                        Let (some (implode (lit "v89")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                  Ident («namespace».Short (implode (lit "v144")))],
                              Ident («namespace».Short (implode (lit "v91")))])
                          (Let (some (implode (lit "v88")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                    Ident («namespace».Short (implode (lit "v144")))],
                                Ident («namespace».Short (implode (lit "v93")))])
                            (Con none
                              [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                  [Con (some («namespace».Short (implode (lit "Mem"))))
                                      [Con (some («namespace».Short (implode (lit "Store32")))) [],
                                        Ident («namespace».Short (implode (lit "v88"))),
                                        Con (some («namespace».Short (implode (lit "Addr"))))
                                          [Ident («namespace».Short (implode (lit "v89"))),
                                            Ident («namespace».Short (implode (lit "v90")))]]],
                                Ident («namespace».Short (implode (lit "v144")))])))])]),
          (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v142"))],
            Mat (Ident («namespace».Short (implode (lit "v142"))))
              [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                    [Pvar (implode (lit "v97")), Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpless"))))
                                [Ident («namespace».Short (implode (lit "v97"))),
                                  Ident («namespace».Short (implode (lit "v96"))),
                                  Ident («namespace».Short (implode (lit "v95")))]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v97")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                    [Pvar (implode (lit "v100")), Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fplessequal"))))
                                [Ident («namespace».Short (implode (lit "v100"))),
                                  Ident («namespace».Short (implode (lit "v99"))),
                                  Ident («namespace».Short (implode (lit "v98")))]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v100")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                    [Pvar (implode (lit "v103")), Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpequal"))))
                                [Ident («namespace».Short (implode (lit "v103"))),
                                  Ident («namespace».Short (implode (lit "v102"))),
                                  Ident («namespace».Short (implode (lit "v101")))]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v103")))]]),
                (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                    [Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpabs"))))
                                [Ident («namespace».Short (implode (lit "v105"))),
                                  Ident («namespace».Short (implode (lit "v104")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                    [Pvar (implode (lit "v107")), Pvar (implode (lit "v106"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpneg"))))
                                [Ident («namespace».Short (implode (lit "v107"))),
                                  Ident («namespace».Short (implode (lit "v106")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                    [Pvar (implode (lit "v109")), Pvar (implode (lit "v108"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpsqrt"))))
                                [Ident («namespace».Short (implode (lit "v109"))),
                                  Ident («namespace».Short (implode (lit "v108")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                    [Pvar (implode (lit "v112")), Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpadd"))))
                                [Ident («namespace».Short (implode (lit "v112"))),
                                  Ident («namespace».Short (implode (lit "v111"))),
                                  Ident («namespace».Short (implode (lit "v110")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                    [Pvar (implode (lit "v115")), Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpsub"))))
                                [Ident («namespace».Short (implode (lit "v115"))),
                                  Ident («namespace».Short (implode (lit "v114"))),
                                  Ident («namespace».Short (implode (lit "v113")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                    [Pvar (implode (lit "v118")), Pvar (implode (lit "v117")), Pvar (implode (lit "v116"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpmul"))))
                                [Ident («namespace».Short (implode (lit "v118"))),
                                  Ident («namespace».Short (implode (lit "v117"))),
                                  Ident («namespace».Short (implode (lit "v116")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                    [Pvar (implode (lit "v121")), Pvar (implode (lit "v120")), Pvar (implode (lit "v119"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpdiv"))))
                                [Ident («namespace».Short (implode (lit "v121"))),
                                  Ident («namespace».Short (implode (lit "v120"))),
                                  Ident («namespace».Short (implode (lit "v119")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                    [Pvar (implode (lit "v124")), Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpfma"))))
                                [Ident («namespace».Short (implode (lit "v124"))),
                                  Ident («namespace».Short (implode (lit "v123"))),
                                  Ident («namespace».Short (implode (lit "v122")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                    [Pvar (implode (lit "v126")), Pvar (implode (lit "v125"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpmov"))))
                                [Ident («namespace».Short (implode (lit "v126"))),
                                  Ident («namespace».Short (implode (lit "v125")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                    [Pvar (implode (lit "v129")), Pvar (implode (lit "v128")), Pvar (implode (lit "v127"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                                [Ident («namespace».Short (implode (lit "v129"))),
                                  Ident («namespace».Short (implode (lit "v128"))),
                                  Ident («namespace».Short (implode (lit "v127")))]]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v129"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v128"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                    [Pvar (implode (lit "v137")), Pvar (implode (lit "v136")), Pvar (implode (lit "v135"))],
                  Let (some (implode (lit "v134")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v144")))],
                        Ident («namespace».Short (implode (lit "v136")))])
                    (Let (some (implode (lit "v133")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                              Ident («namespace».Short (implode (lit "v144")))],
                          Ident («namespace».Short (implode (lit "v135")))])
                      (Let (some (implode (lit "v132")))
                        (ast.If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v134"))),
                              Ident («namespace».Short (implode (lit "v133")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v136"))),
                              Ident («namespace».Short (implode (lit "v135")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v134"))),
                              Ident («namespace».Short (implode (lit "v133")))]))
                        (Mat (Ident («namespace».Short (implode (lit "v132"))))
                          [(Pcon none [Pvar (implode (lit "v131")), Pvar (implode (lit "v130"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Fp"))))
                                        [Con (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                                            [Ident («namespace».Short (implode (lit "v137"))),
                                              Ident («namespace».Short (implode (lit "v131"))),
                                              Ident («namespace».Short (implode (lit "v130")))]]],
                                  Ident («namespace».Short (implode (lit "v144")))])])))),
                (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                    [Pvar (implode (lit "v139")), Pvar (implode (lit "v138"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fptoint"))))
                                [Ident («namespace».Short (implode (lit "v139"))),
                                  Ident («namespace».Short (implode (lit "v138")))]]],
                      Ident («namespace».Short (implode (lit "v144")))]),
                (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                    [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Inst_1"))))
                        [Con (some («namespace».Short (implode (lit "Fp"))))
                            [Con (some («namespace».Short (implode (lit "Fpfromint"))))
                                [Ident («namespace».Short (implode (lit "v141"))),
                                  Ident («namespace».Short (implode (lit "v140")))]]],
                      Ident («namespace».Short (implode (lit "v144")))])])]))

/- HOL4: from_wordProg_env_78 = write «word_copy_copy_prop_inst» word_copy_copy_prop_inst_v from_wordProg_env_77 -/
def from_wordProg_env_78 : sem_env v :=
  write (implode (lit "word_copy_copy_prop_inst")) word_copy_copy_prop_inst_v from_wordProg_env_77

/- HOL4: word_copy_lookup_store_eq_v =
  Closure (merge_env from_wordProg_env_78 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp
                [Var (Long «Alist» (Short «lookup»));
                 App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v3»)]];
              Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)];
                  App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])])])) -/
def word_copy_lookup_store_eq_v : v :=
  Closure (merge_env from_wordProg_env_78 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                    Ident («namespace».Short (implode (lit "v3")))]],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                      Ident («namespace».Short (implode (lit "v3")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v1")))])])]))

/- HOL4: from_wordProg_env_79 = write «word_copy_lookup_store_eq» word_copy_lookup_store_eq_v from_wordProg_env_78 -/
def from_wordProg_env_79 : sem_env v :=
  write (implode (lit "word_copy_lookup_store_eq")) word_copy_lookup_store_eq_v from_wordProg_env_78

/- HOL4: word_copy_set_store_eq_v =
  Closure (merge_env from_wordProg_env_79 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (If (App Opapp [Var (Short «reg_alloc_is_alloc_var»); Var (Short «v5»)])
             (Mat
                (Mat
                   (App Opapp
                      [App Opapp [Var (Short «sptree_lookup»); Var (Short «v5»)];
                       App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]])
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     If
                       (App Equality
                          [App Opapp
                             [App Opapp [Var (Short «sptree_lookup»); Var (Short «v1»)];
                              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]];
                           Con (SOME (Short «None»)) []]) (Con (SOME (Short «None»)) [])
                       (Con (SOME (Short «Some»)) [Var (Short «v1»)]))])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Short «Recordtypecopy_state»))
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v5»)];
                           App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v3»)]];
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [Var (Short «sptree_insert_1»);
                              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                           Var (Short «v5»)];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v3»)]];
                     Con (SOME (Short «::»))
                       [Con NONE
                          [Var (Short «v4»);
                           App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)]];
                        App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v3»)]];
                     App (Arith Add IntT)
                       [App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v3»)];
                        Lit (IntLit 1)]]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                  App Opapp
                    [App Opapp
                       [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq_fupd»);
                        App Opapp
                          [Var (Short «const»);
                           Con (SOME (Short «::»))
                             [Con NONE [Var (Short «v4»); Var (Short «v2»)];
                              App Opapp
                                [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v3»)]]]];
                     Var (Short «v3»)])]) (Var (Short «word_copy_empty_eq»))))) -/
def word_copy_set_store_eq_v : v :=
  Closure (merge_env from_wordProg_env_79 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (ast.If
          (App Opapp
            [Ident («namespace».Short (implode (lit "reg_alloc_is_alloc_var"))),
              Ident («namespace».Short (implode (lit "v5")))])
          (Mat
            (Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                      Ident («namespace».Short (implode (lit "v3")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  ast.If
                    (App Equality
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (Con (some («namespace».Short (implode (lit "None")))) [])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v1")))]))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                    Ident («namespace».Short (implode (lit "v3")))]],
                            Ident («namespace».Short (implode (lit "v5")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v4"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App (Arith ast.Add IntT)
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Lit (IntLit (int_of_num 1))]]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq_fupd"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "const"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                App Opapp
                                  [Ident
                                      («namespace».Short
                                        (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                                    Ident («namespace».Short (implode (lit "v3")))]]]],
                    Ident («namespace».Short (implode (lit "v3")))])])
          (Ident («namespace».Short (implode (lit "word_copy_empty_eq")))))))

/- HOL4: from_wordProg_env_80 = write «word_copy_set_store_eq» word_copy_set_store_eq_v from_wordProg_env_79 -/
def from_wordProg_env_80 : sem_env v :=
  write (implode (lit "word_copy_set_store_eq")) word_copy_set_store_eq_v from_wordProg_env_79

/- HOL4: word_copy_merge_eqs_v =
  Closure (merge_env from_wordProg_env_80 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v5»
       (Con (SOME (Short «Recordtypecopy_state»))
          [App Opapp
             [App Opapp
                [Var (Short «sptree_inter_eq»);
                 App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefto_eq»); Var (Short «v5»)]];
           App Opapp
             [App Opapp
                [Var (Short «sptree_inter_eq»);
                 App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldeffrom_eq»); Var (Short «v5»)]];
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «filter»));
                 Fun «v3»
                   (Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Log Andalso
                          (App Equality
                             [App Opapp
                                [App Opapp
                                   [Var (Long «Alist» (Short «lookup»));
                                    App Opapp
                                      [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v4»)]];
                                 Var (Short «v2»)]; Con (SOME (Short «Some»)) [Var (Short «v1»)]])
                          (App Equality
                             [App Opapp
                                [App Opapp
                                   [Var (Long «Alist» (Short «lookup»));
                                    App Opapp
                                      [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v5»)]];
                                 Var (Short «v2»)]; Con (SOME (Short «Some»)) [Var (Short «v1»)]]))])];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefstore_to_eq»); Var (Short «v4»)]];
           App Opapp
             [App Opapp
                [Var (Short «max»);
                 App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v4»)]];
              App Opapp [Var (Short «word_copy_recordtypecopy_stateseldefnext»); Var (Short «v5»)]]])) -/
def word_copy_merge_eqs_v : v :=
  Closure (merge_env from_wordProg_env_80 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Con (some («namespace».Short (implode (lit "Recordtypecopy_state"))))
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefto_eq"))),
                  Ident («namespace».Short (implode (lit "v5")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldeffrom_eq"))),
                  Ident («namespace».Short (implode (lit "v5")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                  Fun (implode (lit "v3"))
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Log Andalso
                            (App Equality
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Alist"))
                                            («namespace».Short (implode (lit "lookup")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                                            Ident («namespace».Short (implode (lit "v4")))]],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v1")))]])
                            (App Equality
                              [App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "Alist"))
                                            («namespace».Short (implode (lit "lookup")))),
                                        App Opapp
                                          [Ident
                                              («namespace».Short
                                                (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                                            Ident («namespace».Short (implode (lit "v5")))]],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v1")))]]))])],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefstore_to_eq"))),
                  Ident («namespace».Short (implode (lit "v4")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "max"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                      Ident («namespace».Short (implode (lit "v4")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "word_copy_recordtypecopy_stateseldefnext"))),
                  Ident («namespace».Short (implode (lit "v5")))]]]))

/- HOL4: from_wordProg_env_81 = write «word_copy_merge_eqs» word_copy_merge_eqs_v from_wordProg_env_80 -/
def from_wordProg_env_81 : sem_env v :=
  write (implode (lit "word_copy_merge_eqs")) word_copy_merge_eqs_v from_wordProg_env_80

/- HOL4: word_copy_copy_prop_share_v =
  Closure (merge_env from_wordProg_env_81 (merge_env reg_allocProg_env_149 init_env)) «v35»
    (Fun «v34»
       (Mat (Var (Short «v35»))
          [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Var (Short «v35»));
           (Pcon (SOME (Short «Var_1»)) [Pvar «v2»],
            Con (SOME (Short «Var_1»))
              [App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v34»)]; Var (Short «v2»)]]);
           (Pcon (SOME (Short «Lookup»)) [Pvar «v3»],Var (Short «v35»));
           (Pcon (SOME (Short «Load_1»)) [Pvar «v4»],Var (Short «v35»));
           (Pcon (SOME (Short «Op»)) [Pvar «v30»; Pvar «v29»],
            Mat (Var (Short «v30»))
              [(Pcon (SOME (Short «Add»)) [],
                Mat (Var (Short «v29»))
                  [(Pcon (SOME (Short «[]»)) [],Var (Short «v35»));
                   (Pcon (SOME (Short «::»)) [Pvar «v28»; Pvar «v27»],
                    Mat (Var (Short «v28»))
                      [(Pcon (SOME (Short «Const_2»)) [Pvar «v5»],Var (Short «v35»));
                       (Pcon (SOME (Short «Var_1»)) [Pvar «v19»],
                        Mat (Var (Short «v27»))
                          [(Pcon (SOME (Short «[]»)) [],Var (Short «v35»));
                           (Pcon (SOME (Short «::»)) [Pvar «v18»; Pvar «v17»],
                            Mat (Var (Short «v18»))
                              [(Pcon (SOME (Short «Const_2»)) [Pvar «v8»],
                                Mat (Var (Short «v17»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Con (SOME (Short «Op»))
                                      [Con (SOME (Short «Add»)) [];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Short «Var_1»))
                                            [App Opapp
                                               [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v34»)];
                                                Var (Short «v19»)]];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Short «Const_2»)) [Var (Short «v8»)];
                                             Con (SOME (Short «[]»)) []]]]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],Var (Short «v35»))]);
                               (Pcon (SOME (Short «Var_1»)) [Pvar «v9»],Var (Short «v35»));
                               (Pcon (SOME (Short «Lookup»)) [Pvar «v10»],Var (Short «v35»));
                               (Pcon (SOME (Short «Load_1»)) [Pvar «v11»],Var (Short «v35»));
                               (Pcon (SOME (Short «Op»)) [Pvar «v13»; Pvar «v12»],Var (Short «v35»));
                               (Pcon (SOME (Short «Shift_2»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»],Var (Short «v35»))])]);
                       (Pcon (SOME (Short «Lookup»)) [Pvar «v20»],Var (Short «v35»));
                       (Pcon (SOME (Short «Load_1»)) [Pvar «v21»],Var (Short «v35»));
                       (Pcon (SOME (Short «Op»)) [Pvar «v23»; Pvar «v22»],Var (Short «v35»));
                       (Pcon (SOME (Short «Shift_2»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»],Var (Short «v35»))])]);
               (Pcon (SOME (Short «Sub»)) [],Var (Short «v35»)); (Pcon (SOME (Short «And»)) [],Var (Short «v35»));
               (Pcon (SOME (Short «Or»)) [],Var (Short «v35»)); (Pcon (SOME (Short «Xor»)) [],Var (Short «v35»))]);
           (Pcon (SOME (Short «Shift_2»)) [Pvar «v33»; Pvar «v32»; Pvar «v31»],Var (Short «v35»))])) -/
def word_copy_copy_prop_share_v : v :=
  Closure (merge_env from_wordProg_env_81 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v35"))
    (Fun (implode (lit "v34"))
      (Mat (Ident («namespace».Short (implode (lit "v35"))))
        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v35")))),
          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Var_1"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                        Ident («namespace».Short (implode (lit "v34")))],
                    Ident («namespace».Short (implode (lit "v2")))]]),
          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v3"))],
            Ident («namespace».Short (implode (lit "v35")))),
          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v4"))],
            Ident («namespace».Short (implode (lit "v35")))),
          (Pcon (some («namespace».Short (implode (lit "Op"))))
              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
            Mat (Ident («namespace».Short (implode (lit "v30"))))
              [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
                  Mat (Ident («namespace».Short (implode (lit "v29"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v35")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                        Mat (Ident («namespace».Short (implode (lit "v28"))))
                          [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v5"))],
                              Ident («namespace».Short (implode (lit "v35")))),
                            (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v19"))],
                              Mat (Ident («namespace».Short (implode (lit "v27"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Ident («namespace».Short (implode (lit "v35")))),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Const_2"))))
                                            [Pvar (implode (lit "v8"))],
                                          Mat (Ident («namespace».Short (implode (lit "v17"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con (some («namespace».Short (implode (lit "Op"))))
                                                  [Con (some («namespace».Short (implode (lit "Add")))) [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con (some («namespace».Short (implode (lit "Var_1"))))
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "word_copy_lookup_eq"))),
                                                                    Ident («namespace».Short (implode (lit "v34")))],
                                                                Ident («namespace».Short (implode (lit "v19")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con (some («namespace».Short (implode (lit "Const_2"))))
                                                              [Ident («namespace».Short (implode (lit "v8")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                Ident («namespace».Short (implode (lit "v35"))))]),
                                        (Pcon (some («namespace».Short (implode (lit "Var_1"))))
                                            [Pvar (implode (lit "v9"))],
                                          Ident («namespace».Short (implode (lit "v35")))),
                                        (Pcon (some («namespace».Short (implode (lit "Lookup"))))
                                            [Pvar (implode (lit "v10"))],
                                          Ident («namespace».Short (implode (lit "v35")))),
                                        (Pcon (some («namespace».Short (implode (lit "Load_1"))))
                                            [Pvar (implode (lit "v11"))],
                                          Ident («namespace».Short (implode (lit "v35")))),
                                        (Pcon (some («namespace».Short (implode (lit "Op"))))
                                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          Ident («namespace».Short (implode (lit "v35")))),
                                        (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                                              Pvar (implode (lit "v14"))],
                                          Ident («namespace».Short (implode (lit "v35"))))])]),
                            (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v20"))],
                              Ident («namespace».Short (implode (lit "v35")))),
                            (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v21"))],
                              Ident («namespace».Short (implode (lit "v35")))),
                            (Pcon (some («namespace».Short (implode (lit "Op"))))
                                [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                              Ident («namespace».Short (implode (lit "v35")))),
                            (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                              Ident («namespace».Short (implode (lit "v35"))))])]),
                (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
                  Ident («namespace».Short (implode (lit "v35")))),
                (Pcon (some («namespace».Short (implode (lit "And")))) [],
                  Ident («namespace».Short (implode (lit "v35")))),
                (Pcon (some («namespace».Short (implode (lit "Or")))) [],
                  Ident («namespace».Short (implode (lit "v35")))),
                (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
                  Ident («namespace».Short (implode (lit "v35"))))]),
          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
              [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
            Ident («namespace».Short (implode (lit "v35"))))]))

/- HOL4: from_wordProg_env_82 = write «word_copy_copy_prop_share» word_copy_copy_prop_share_v from_wordProg_env_81 -/
def from_wordProg_env_82 : sem_env v :=
  write (implode (lit "word_copy_copy_prop_share")) word_copy_copy_prop_share_v from_wordProg_env_81

/- HOL4: word_copy_copy_prop_prog_v =
  Recclosure (merge_env from_wordProg_env_82 (merge_env reg_allocProg_env_149 init_env))
    [(«word_copy_copy_prop_prog»,«v114»,
      Fun «v115»
        (Mat (Var (Short «v114»))
           [(Pcon (SOME (Short «Skip_1»)) [],Con NONE [Con (SOME (Short «Skip_1»)) []; Var (Short «v115»)]);
            (Pcon (SOME (Short «Move»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v7»)])
               (Let (SOME «v5»)
                  (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v7»)])
                  (If
                     (App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «all»));
                            Fun «v1»
                              (App (Arith Not BoolT)
                                 [App Opapp
                                    [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v1»)]; Var (Short «v5»)]])];
                         Var (Short «v6»)])
                     (Let (SOME «v4»)
                        (App Opapp
                           [App Opapp [Var (Short «word_copy_copy_prop_move»); Var (Short «v7»)]; Var (Short «v115»)])
                        (Mat (Var (Short «v4»))
                           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                             Con NONE [Con (SOME (Short «Move»)) [Var (Short «v8»); Var (Short «v3»)]; Var (Short «v2»)])]))
                     (Con NONE
                        [Con (SOME (Short «Move»)) [Var (Short «v8»); Var (Short «v7»)];
                         Var (Short «word_copy_empty_eq»)]))));
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v9»],
             App Opapp [App Opapp [Var (Short «word_copy_copy_prop_inst»); Var (Short «v9»)]; Var (Short «v115»)]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v11»; Pvar «v10»],
             Con NONE
               [Con (SOME (Short «Assign»)) [Var (Short «v11»); Var (Short «v10»)]; Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Get»)) [Pvar «v17»; Pvar «v16»],
             Mat
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_store_eq»); Var (Short «v115»)]; Var (Short «v16»)])
               [(Pcon (SOME (Short «None»)) [],
                 Con NONE
                   [Con (SOME (Short «Get»)) [Var (Short «v17»); Var (Short «v16»)];
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «word_copy_set_store_eq»);
                             App Opapp
                               [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v115»)]; Var (Short «v17»)]];
                          Var (Short «v16»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                 If (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v15»); Var (Short «v17»)]])
                   (Let (SOME «v14»)
                      (App Opapp
                         [App Opapp
                            [Var (Short «word_copy_copy_prop_move»);
                             Con (SOME (Short «::»))
                               [Con NONE [Var (Short «v17»); Var (Short «v15»)]; Con (SOME (Short «[]»)) []]];
                          Var (Short «v115»)])
                      (Mat (Var (Short «v14»))
                         [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                           Con NONE [Con (SOME (Short «Move»)) [Lit (IntLit 0); Var (Short «v13»)]; Var (Short «v12»)])]))
                   (Con NONE [Con (SOME (Short «Skip_1»)) []; Var (Short «v115»)]))]);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v29»; Pvar «v28»],
             Mat (Var (Short «v28»))
               [(Pcon (SOME (Short «Const_2»)) [Pvar «v18»],
                 Con NONE
                   [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Var (Short «v28»)]; Var (Short «word_copy_empty_eq»)]);
                (Pcon (SOME (Short «Var_1»)) [Pvar «v20»],
                 Let (SOME «v19»)
                   (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v20»)])
                   (Con NONE
                      [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Con (SOME (Short «Var_1»)) [Var (Short «v19»)]];
                       App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «word_copy_set_store_eq»); Var (Short «v115»)]; Var (Short «v29»)];
                          Var (Short «v20»)]]));
                (Pcon (SOME (Short «Lookup»)) [Pvar «v21»],
                 Con NONE
                   [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Var (Short «v28»)]; Var (Short «word_copy_empty_eq»)]);
                (Pcon (SOME (Short «Load_1»)) [Pvar «v22»],
                 Con NONE
                   [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Var (Short «v28»)]; Var (Short «word_copy_empty_eq»)]);
                (Pcon (SOME (Short «Op»)) [Pvar «v24»; Pvar «v23»],
                 Con NONE
                   [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Var (Short «v28»)]; Var (Short «word_copy_empty_eq»)]);
                (Pcon (SOME (Short «Shift_2»)) [Pvar «v27»; Pvar «v26»; Pvar «v25»],
                 Con NONE
                   [Con (SOME (Short «Set_1»)) [Var (Short «v29»); Var (Short «v28»)]; Var (Short «word_copy_empty_eq»)])]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v31»; Pvar «v30»],
             Con NONE
               [Con (SOME (Short «Store_1»)) [Var (Short «v31»); Var (Short «v30»)]; Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v35»],
             Let (SOME «v34»)
               (App Opapp [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v35»)]; Var (Short «v115»)])
               (Mat (Var (Short «v34»))
                  [(Pcon NONE [Pvar «v33»; Pvar «v32»],
                    Con NONE [Con (SOME (Short «Mustterminate»)) [Var (Short «v33»)]; Var (Short «v32»)])]));
            (Pcon (SOME (Short «Call_1»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
             Con NONE
               [Con (SOME (Short «Call_1»)) [Var (Short «v39»); Var (Short «v38»); Var (Short «v37»); Var (Short «v36»)];
                Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v47»; Pvar «v46»],
             Let (SOME «v45»)
               (App Opapp [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v47»)]; Var (Short «v115»)])
               (Mat (Var (Short «v45»))
                  [(Pcon NONE [Pvar «v44»; Pvar «v43»],
                    Let (SOME «v42»)
                      (App Opapp
                         [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v46»)]; Var (Short «v43»)])
                      (Mat (Var (Short «v42»))
                         [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                           Con NONE
                             [Con (SOME (Short «Seq_2»)) [Var (Short «v44»); Var (Short «v41»)]; Var (Short «v40»)])]))]));
            (Pcon (SOME (Short «If»)) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»; Pvar «v56»],
             Let (SOME «v55»)
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v59»)])
               (Let (SOME «v54»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq_imm»); Var (Short «v115»)]; Var (Short «v58»)])
                  (Let (SOME «v53»)
                     (App Opapp
                        [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v57»)]; Var (Short «v115»)])
                     (Mat (Var (Short «v53»))
                        [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                          Let (SOME «v50»)
                            (App Opapp
                               [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v56»)];
                                Var (Short «v115»)])
                            (Mat (Var (Short «v50»))
                               [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                 Con NONE
                                   [Con (SOME (Short «If»))
                                      [Var (Short «v60»); Var (Short «v55»); Var (Short «v54»); Var (Short «v52»);
                                       Var (Short «v49»)];
                                    App Opapp
                                      [App Opapp [Var (Short «word_copy_merge_eqs»); Var (Short «v51»)];
                                       Var (Short «v48»)]])]))]))));
            (Pcon (SOME (Short «Loop»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
             Let (SOME «v63»)
               (App Opapp
                  [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v65»)];
                   Var (Short «word_copy_empty_eq»)])
               (Mat (Var (Short «v63»))
                  [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                    Con NONE
                      [Con (SOME (Short «Loop»)) [Var (Short «v66»); Var (Short «v62»); Var (Short «v64»)];
                       Var (Short «word_copy_empty_eq»)])]));
            (Pcon (SOME (Short «Alloc»)) [Pvar «v68»; Pvar «v67»],
             Con NONE
               [Con (SOME (Short «Alloc»)) [Var (Short «v68»); Var (Short «v67»)]; Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
             Con NONE
               [Con (SOME (Short «Storeconsts»))
                  [Var (Short «v73»); Var (Short «v72»); Var (Short «v71»); Var (Short «v70»); Var (Short «v69»)];
                App Opapp
                  [App Opapp [Var (Short «word_copy_remove_eqs»); Var (Short «v115»)];
                   Con (SOME (Short «::»))
                     [Var (Short «v73»);
                      Con (SOME (Short «::»))
                        [Var (Short «v72»);
                         Con (SOME (Short «::»))
                           [Var (Short «v71»); Con (SOME (Short «::»)) [Var (Short «v70»); Con (SOME (Short «[]»)) []]]]]]]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v75»],
             Let (SOME «v74»)
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v75»)])
               (Con NONE [Con (SOME (Short «Raise»)) [Var (Short «v74»)]; Var (Short «v115»)]));
            (Pcon (SOME (Short «Return_1»)) [Pvar «v79»; Pvar «v78»],
             Let (SOME «v77»)
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v79»)])
               (Let (SOME «v76»)
                  (App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]]; Var (Short «v78»)])
                  (Con NONE [Con (SOME (Short «Return_1»)) [Var (Short «v77»); Var (Short «v76»)]; Var (Short «v115»)])));
            (Pcon (SOME (Short «Break»)) [Pvar «v80»],
             Con NONE [Con (SOME (Short «Break»)) [Var (Short «v80»)]; Var (Short «v115»)]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v81»],
             Con NONE [Con (SOME (Short «Continue»)) [Var (Short «v81»)]; Var (Short «v115»)]);
            (Pcon (SOME (Short «Tick»)) [],Con NONE [Con (SOME (Short «Tick»)) []; Var (Short «v115»)]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v86»; Pvar «v85»; Pvar «v84»],
             Let (SOME «v83»)
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v84»)])
               (Let (SOME «v82»)
                  (If (App (Test Equal IntT) [Var (Short «v83»); Var (Short «v85»)]) (Var (Short «v84»))
                     (Var (Short «v83»)))
                  (Con NONE
                     [Con (SOME (Short «Opcurrheap»)) [Var (Short «v86»); Var (Short «v85»); Var (Short «v82»)];
                      App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v115»)]; Var (Short «v85»)]])));
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v88»; Pvar «v87»],
             Con NONE
               [Con (SOME (Short «Locvalue»)) [Var (Short «v88»); Var (Short «v87»)];
                App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v115»)]; Var (Short «v88»)]]);
            (Pcon (SOME (Short «Install»)) [Pvar «v94»; Pvar «v93»; Pvar «v92»; Pvar «v91»; Pvar «v90»; Pvar «v89»],
             Con NONE
               [Con (SOME (Short «Install»))
                  [Var (Short «v94»); Var (Short «v93»); Var (Short «v92»); Var (Short «v91»); Var (Short «v90»);
                   Var (Short «v89»)]; Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v98»; Pvar «v97»],
             Let (SOME «v96»)
               (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v98»)])
               (Let (SOME «v95»)
                  (App Opapp [App Opapp [Var (Short «word_copy_lookup_eq»); Var (Short «v115»)]; Var (Short «v97»)])
                  (Con NONE
                     [Con (SOME (Short «Databufferwrite»)) [Var (Short «v96»); Var (Short «v95»)]; Var (Short «v115»)])));
            (Pcon (SOME (Short «Ffi»)) [Pvar «v104»; Pvar «v103»; Pvar «v102»; Pvar «v101»; Pvar «v100»; Pvar «v99»],
             Con NONE
               [Con (SOME (Short «Ffi»))
                  [Var (Short «v104»); Var (Short «v103»); Var (Short «v102»); Var (Short «v101»); Var (Short «v100»);
                   Var (Short «v99»)]; Var (Short «word_copy_empty_eq»)]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v108»; Pvar «v107»; Pvar «v106»],
             Let (SOME «v105»)
               (App Opapp [App Opapp [Var (Short «word_copy_copy_prop_share»); Var (Short «v106»)]; Var (Short «v115»)])
               (Con NONE
                  [Con (SOME (Short «Shareinst»)) [Var (Short «v108»); Var (Short «v107»); Var (Short «v105»)];
                   App Opapp [App Opapp [Var (Short «word_copy_remove_eq»); Var (Short «v115»)]; Var (Short «v107»)]]));
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v113»; Pvar «v112»; Pvar «v111»; Pvar «v110»; Pvar «v109»],
             Con NONE
               [Con (SOME (Short «Ptreq»))
                  [Var (Short «v113»); Var (Short «v112»); Var (Short «v111»); Var (Short «v110»); Var (Short «v109»)];
                Var (Short «word_copy_empty_eq»)])]))] «word_copy_copy_prop_prog» -/
def word_copy_copy_prop_prog_v : v :=
  Recclosure (merge_env from_wordProg_env_82 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_copy_copy_prop_prog"), implode (lit "v114"),
        Fun (implode (lit "v115"))
          (Mat (Ident («namespace».Short (implode (lit "v114"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                    Ident («namespace».Short (implode (lit "v115")))]),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Let (some (implode (lit "v6")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  (Let (some (implode (lit "v5")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "snd")))],
                        Ident («namespace».Short (implode (lit "v7")))])
                    (ast.If
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                              Fun (implode (lit "v1"))
                                (App (Arith ast.Not BoolT)
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "member")))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v5")))]])],
                          Ident («namespace».Short (implode (lit "v6")))])
                      (Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_copy_prop_move"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v115")))])
                        (Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Move"))))
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v2")))])]))
                      (Con none
                        [Con (some («namespace».Short (implode (lit "Move"))))
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))])))),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_copy_copy_prop_inst"))),
                        Ident («namespace».Short (implode (lit "v9")))],
                    Ident («namespace».Short (implode (lit "v115")))]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Assign"))))
                      [Ident («namespace».Short (implode (lit "v11"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_store_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v16")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Get"))))
                            [Ident («namespace».Short (implode (lit "v17"))),
                              Ident («namespace».Short (implode (lit "v16")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_set_store_eq"))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                              Ident («namespace».Short (implode (lit "v115")))],
                                          Ident («namespace».Short (implode (lit "v17")))]],
                                  Ident («namespace».Short (implode (lit "v16")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                      ast.If
                        (App (Arith ast.Not BoolT)
                          [App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v15"))),
                                Ident («namespace».Short (implode (lit "v17")))]])
                        (Let (some (implode (lit "v14")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_copy_prop_move"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con none
                                        [Ident («namespace».Short (implode (lit "v17"))),
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v115")))])
                          (Mat (Ident («namespace».Short (implode (lit "v14"))))
                            [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Move"))))
                                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v12")))])]))
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                            Ident («namespace».Short (implode (lit "v115")))]))]),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Mat (Ident («namespace».Short (implode (lit "v28"))))
                  [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v18"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
                    (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v20"))],
                      Let (some (implode (lit "v19")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v115")))],
                            Ident («namespace».Short (implode (lit "v20")))])
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Set_1"))))
                              [Ident («namespace».Short (implode (lit "v29"))),
                                Con (some («namespace».Short (implode (lit "Var_1"))))
                                  [Ident («namespace».Short (implode (lit "v19")))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_copy_set_store_eq"))),
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Ident («namespace».Short (implode (lit "v29")))],
                                Ident («namespace».Short (implode (lit "v20")))]])),
                    (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v21"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
                    (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v22"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
                    (Pcon (some («namespace».Short (implode (lit "Op"))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
                    (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                        [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Set_1"))))
                            [Ident («namespace».Short (implode (lit "v29"))),
                              Ident («namespace».Short (implode (lit "v28")))],
                          Ident («namespace».Short (implode (lit "word_copy_empty_eq")))])]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Store_1"))))
                      [Ident («namespace».Short (implode (lit "v31"))),
                        Ident («namespace».Short (implode (lit "v30")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v35"))],
                Let (some (implode (lit "v34")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                          Ident («namespace».Short (implode (lit "v35")))],
                      Ident («namespace».Short (implode (lit "v115")))])
                  (Mat (Ident («namespace».Short (implode (lit "v34"))))
                    [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Mustterminate"))))
                              [Ident («namespace».Short (implode (lit "v33")))],
                            Ident («namespace».Short (implode (lit "v32")))])])),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Call_1"))))
                      [Ident («namespace».Short (implode (lit "v39"))), Ident («namespace».Short (implode (lit "v38"))),
                        Ident («namespace».Short (implode (lit "v37"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                Let (some (implode (lit "v45")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                          Ident («namespace».Short (implode (lit "v47")))],
                      Ident («namespace».Short (implode (lit "v115")))])
                  (Mat (Ident («namespace».Short (implode (lit "v45"))))
                    [(Pcon none [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                        Let (some (implode (lit "v42")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                                  Ident («namespace».Short (implode (lit "v46")))],
                              Ident («namespace».Short (implode (lit "v43")))])
                          (Mat (Ident («namespace».Short (implode (lit "v42"))))
                            [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Seq_2"))))
                                      [Ident («namespace».Short (implode (lit "v44"))),
                                        Ident («namespace».Short (implode (lit "v41")))],
                                    Ident («namespace».Short (implode (lit "v40")))])]))])),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                    Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                Let (some (implode (lit "v55")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v59")))])
                  (Let (some (implode (lit "v54")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq_imm"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v58")))])
                    (Let (some (implode (lit "v53")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                              Ident («namespace».Short (implode (lit "v57")))],
                          Ident («namespace».Short (implode (lit "v115")))])
                      (Mat (Ident («namespace».Short (implode (lit "v53"))))
                        [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                            Let (some (implode (lit "v50")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                                      Ident («namespace».Short (implode (lit "v56")))],
                                  Ident («namespace».Short (implode (lit "v115")))])
                              (Mat (Ident («namespace».Short (implode (lit "v50"))))
                                [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "If"))))
                                          [Ident («namespace».Short (implode (lit "v60"))),
                                            Ident («namespace».Short (implode (lit "v55"))),
                                            Ident («namespace».Short (implode (lit "v54"))),
                                            Ident («namespace».Short (implode (lit "v52"))),
                                            Ident («namespace».Short (implode (lit "v49")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "word_copy_merge_eqs"))),
                                                Ident («namespace».Short (implode (lit "v51")))],
                                            Ident («namespace».Short (implode (lit "v48")))]])]))])))),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                Let (some (implode (lit "v63")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                          Ident («namespace».Short (implode (lit "v65")))],
                      Ident («namespace».Short (implode (lit "word_copy_empty_eq")))])
                  (Mat (Ident («namespace».Short (implode (lit "v63"))))
                    [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Loop"))))
                              [Ident («namespace».Short (implode (lit "v66"))),
                                Ident («namespace».Short (implode (lit "v62"))),
                                Ident («namespace».Short (implode (lit "v64")))],
                            Ident («namespace».Short (implode (lit "word_copy_empty_eq")))])])),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Alloc"))))
                      [Ident («namespace».Short (implode (lit "v68"))),
                        Ident («namespace».Short (implode (lit "v67")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                    Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Storeconsts"))))
                      [Ident («namespace».Short (implode (lit "v73"))), Ident («namespace».Short (implode (lit "v72"))),
                        Ident («namespace».Short (implode (lit "v71"))),
                        Ident («namespace».Short (implode (lit "v70"))),
                        Ident («namespace».Short (implode (lit "v69")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eqs"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v73"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v72"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v71"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v70"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v75"))],
                Let (some (implode (lit "v74")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v75")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Raise"))))
                        [Ident («namespace».Short (implode (lit "v74")))],
                      Ident («namespace».Short (implode (lit "v115")))])),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                Let (some (implode (lit "v77")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v79")))])
                  (Let (some (implode (lit "v76")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                                Ident («namespace».Short (implode (lit "v115")))]],
                        Ident («namespace».Short (implode (lit "v78")))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Return_1"))))
                          [Ident («namespace».Short (implode (lit "v77"))),
                            Ident («namespace».Short (implode (lit "v76")))],
                        Ident («namespace».Short (implode (lit "v115")))]))),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v80"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Break"))))
                      [Ident («namespace».Short (implode (lit "v80")))],
                    Ident («namespace».Short (implode (lit "v115")))]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v81"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Continue"))))
                      [Ident («namespace».Short (implode (lit "v81")))],
                    Ident («namespace».Short (implode (lit "v115")))]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Tick")))) [],
                    Ident («namespace».Short (implode (lit "v115")))]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v86")), Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                Let (some (implode (lit "v83")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v84")))])
                  (Let (some (implode (lit "v82")))
                    (ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Ident («namespace».Short (implode (lit "v85")))])
                      (Ident («namespace».Short (implode (lit "v84"))))
                      (Ident («namespace».Short (implode (lit "v83")))))
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                          [Ident («namespace».Short (implode (lit "v86"))),
                            Ident («namespace».Short (implode (lit "v85"))),
                            Ident («namespace».Short (implode (lit "v82")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                                Ident («namespace».Short (implode (lit "v115")))],
                            Ident («namespace».Short (implode (lit "v85")))]]))),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Locvalue"))))
                      [Ident («namespace».Short (implode (lit "v88"))),
                        Ident («namespace».Short (implode (lit "v87")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v88")))]]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v94")), Pvar (implode (lit "v93")), Pvar (implode (lit "v92")),
                    Pvar (implode (lit "v91")), Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Install"))))
                      [Ident («namespace».Short (implode (lit "v94"))), Ident («namespace».Short (implode (lit "v93"))),
                        Ident («namespace».Short (implode (lit "v92"))),
                        Ident («namespace».Short (implode (lit "v91"))),
                        Ident («namespace».Short (implode (lit "v90"))),
                        Ident («namespace».Short (implode (lit "v89")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                Let (some (implode (lit "v96")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                          Ident («namespace».Short (implode (lit "v115")))],
                      Ident («namespace».Short (implode (lit "v98")))])
                  (Let (some (implode (lit "v95")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_copy_lookup_eq"))),
                            Ident («namespace».Short (implode (lit "v115")))],
                        Ident («namespace».Short (implode (lit "v97")))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                          [Ident («namespace».Short (implode (lit "v96"))),
                            Ident («namespace».Short (implode (lit "v95")))],
                        Ident («namespace».Short (implode (lit "v115")))]))),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v104")), Pvar (implode (lit "v103")), Pvar (implode (lit "v102")),
                    Pvar (implode (lit "v101")), Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Ffi"))))
                      [Ident («namespace».Short (implode (lit "v104"))),
                        Ident («namespace».Short (implode (lit "v103"))),
                        Ident («namespace».Short (implode (lit "v102"))),
                        Ident («namespace».Short (implode (lit "v101"))),
                        Ident («namespace».Short (implode (lit "v100"))),
                        Ident («namespace».Short (implode (lit "v99")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v108")), Pvar (implode (lit "v107")), Pvar (implode (lit "v106"))],
                Let (some (implode (lit "v105")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word_copy_copy_prop_share"))),
                          Ident («namespace».Short (implode (lit "v106")))],
                      Ident («namespace».Short (implode (lit "v115")))])
                  (Con none
                    [Con (some («namespace».Short (implode (lit "Shareinst"))))
                        [Ident («namespace».Short (implode (lit "v108"))),
                          Ident («namespace».Short (implode (lit "v107"))),
                          Ident («namespace».Short (implode (lit "v105")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_copy_remove_eq"))),
                              Ident («namespace».Short (implode (lit "v115")))],
                          Ident («namespace».Short (implode (lit "v107")))]])),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v113")), Pvar (implode (lit "v112")), Pvar (implode (lit "v111")),
                    Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Ptreq"))))
                      [Ident («namespace».Short (implode (lit "v113"))),
                        Ident («namespace».Short (implode (lit "v112"))),
                        Ident («namespace».Short (implode (lit "v111"))),
                        Ident («namespace».Short (implode (lit "v110"))),
                        Ident («namespace».Short (implode (lit "v109")))],
                    Ident («namespace».Short (implode (lit "word_copy_empty_eq")))])]))]
    (implode (lit "word_copy_copy_prop_prog"))

/- HOL4: from_wordProg_env_83 = write «word_copy_copy_prop_prog» word_copy_copy_prop_prog_v from_wordProg_env_82 -/
def from_wordProg_env_83 : sem_env v :=
  write (implode (lit "word_copy_copy_prop_prog")) word_copy_copy_prop_prog_v from_wordProg_env_82

/- HOL4: word_copy_copy_prop_v =
  Closure (merge_env from_wordProg_env_83 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App Opapp
       [Var (Short «fst»);
        App Opapp
          [App Opapp [Var (Short «word_copy_copy_prop_prog»); Var (Short «v1»)]; Var (Short «word_copy_empty_eq»)]]) -/
def word_copy_copy_prop_v : v :=
  Closure (merge_env from_wordProg_env_83 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "fst"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_copy_copy_prop_prog"))),
                Ident («namespace».Short (implode (lit "v1")))],
            Ident («namespace».Short (implode (lit "word_copy_empty_eq")))]])

/- HOL4: from_wordProg_env_84 = write «word_copy_copy_prop» word_copy_copy_prop_v from_wordProg_env_83 -/
def from_wordProg_env_84 : sem_env v :=
  write (implode (lit "word_copy_copy_prop")) word_copy_copy_prop_v from_wordProg_env_83

/- HOL4: word_unreach_dest_seq_move_v =
  Closure (merge_env from_wordProg_env_84 (merge_env reg_allocProg_env_149 init_env)) «v131»
    (Mat (Var (Short «v131»))
       [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Some»))
           [Con NONE [Var (Short «v2»); Con NONE [Var (Short «v1»); Con (SOME (Short «Skip_1»)) []]]]);
        (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Call_1»)) [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Seq_2»)) [Pvar «v83»; Pvar «v82»],
         Mat (Var (Short «v83»))
           [(Pcon (SOME (Short «Skip_1»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Move»)) [Pvar «v18»; Pvar «v17»],
             Con (SOME (Short «Some»)) [Con NONE [Var (Short «v18»); Con NONE [Var (Short «v17»); Var (Short «v82»)]]]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v19»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Assign»)) [Pvar «v21»; Pvar «v20»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Get»)) [Pvar «v23»; Pvar «v22»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v25»; Pvar «v24»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v27»; Pvar «v26»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v28»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v34»; Pvar «v33»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «If»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Loop»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v44»; Pvar «v43»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
             Con (SOME (Short «None»)) []); (Pcon (SOME (Short «Raise»)) [Pvar «v50»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v52»; Pvar «v51»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Break»)) [Pvar «v53»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Continue»)) [Pvar «v54»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v59»; Pvar «v58»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Install»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»; Pvar «v60»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v67»; Pvar «v66»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»; Pvar «v68»],
             Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»; Pvar «v77»],
             Con (SOME (Short «None»)) [])]);
        (Pcon (SOME (Short «If»)) [Pvar «v88»; Pvar «v87»; Pvar «v86»; Pvar «v85»; Pvar «v84»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Loop»)) [Pvar «v91»; Pvar «v90»; Pvar «v89»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Alloc»)) [Pvar «v93»; Pvar «v92»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Storeconsts»)) [Pvar «v98»; Pvar «v97»; Pvar «v96»; Pvar «v95»; Pvar «v94»],
         Con (SOME (Short «None»)) []); (Pcon (SOME (Short «Raise»)) [Pvar «v99»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Return_1»)) [Pvar «v101»; Pvar «v100»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Break»)) [Pvar «v102»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Continue»)) [Pvar «v103»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Tick»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v106»; Pvar «v105»; Pvar «v104»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Locvalue»)) [Pvar «v108»; Pvar «v107»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Install»)) [Pvar «v114»; Pvar «v113»; Pvar «v112»; Pvar «v111»; Pvar «v110»; Pvar «v109»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v116»; Pvar «v115»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Ffi»)) [Pvar «v122»; Pvar «v121»; Pvar «v120»; Pvar «v119»; Pvar «v118»; Pvar «v117»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Shareinst»)) [Pvar «v125»; Pvar «v124»; Pvar «v123»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Ptreq»)) [Pvar «v130»; Pvar «v129»; Pvar «v128»; Pvar «v127»; Pvar «v126»],
         Con (SOME (Short «None»)) [])]) -/
def word_unreach_dest_seq_move_v : v :=
  Closure (merge_env from_wordProg_env_84 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v131"))
    (Mat (Ident («namespace».Short (implode (lit "v131"))))
      [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Move")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "Skip_1")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Assign"))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Get")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Set_1")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Store_1"))))
            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Call_1"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
            [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
          Mat (Ident («namespace».Short (implode (lit "v83"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con none
                      [Ident («namespace».Short (implode (lit "v18"))),
                        Con none
                          [Ident («namespace».Short (implode (lit "v17"))),
                            Ident («namespace».Short (implode (lit "v82")))]]]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v19"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v28"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                    Pvar (implode (lit "v29"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                    Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v50"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v53"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v54"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63")),
                    Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                    Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79")),
                    Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                Con (some («namespace».Short (implode (lit "None")))) [])]),
        (Pcon (some («namespace».Short (implode (lit "If"))))
            [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")), Pvar (implode (lit "v86")),
              Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Loop"))))
            [Pvar (implode (lit "v91")), Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Alloc"))))
            [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
            [Pvar (implode (lit "v98")), Pvar (implode (lit "v97")), Pvar (implode (lit "v96")),
              Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v99"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Return_1"))))
            [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v102"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v103"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
            [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
            [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Install"))))
            [Pvar (implode (lit "v114")), Pvar (implode (lit "v113")), Pvar (implode (lit "v112")),
              Pvar (implode (lit "v111")), Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
            [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ffi"))))
            [Pvar (implode (lit "v122")), Pvar (implode (lit "v121")), Pvar (implode (lit "v120")),
              Pvar (implode (lit "v119")), Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
            [Pvar (implode (lit "v125")), Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
            [Pvar (implode (lit "v130")), Pvar (implode (lit "v129")), Pvar (implode (lit "v128")),
              Pvar (implode (lit "v127")), Pvar (implode (lit "v126"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_wordProg_env_85 = write «word_unreach_dest_seq_move» word_unreach_dest_seq_move_v from_wordProg_env_84 -/
def from_wordProg_env_85 : sem_env v :=
  write (implode (lit "word_unreach_dest_seq_move")) word_unreach_dest_seq_move_v from_wordProg_env_84

/- HOL4: word_unreach_merge_moves_v =
  Closure (merge_env from_wordProg_env_85 (merge_env reg_allocProg_env_149 init_env)) «v6»
    (Fun «v7»
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v5»
                   (Mat (Var (Short «v5»))
                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                        Mat
                          (App Opapp
                             [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v3»)])
                          [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v4»); Var (Short «v3»)]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con NONE [Var (Short «v4»); Var (Short «v2»)])])])];
              Var (Short «v7»)])
          (App Opapp
             [App Opapp [Var (Short «misc_anub»); App ListAppend [Var (Short «v1»); Var (Short «v6»)]];
              Con (SOME (Short «[]»)) []]))) -/
def word_unreach_merge_moves_v : v :=
  Closure (merge_env from_wordProg_env_85 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Let (some (implode (lit "v1")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Alist"))
                                      («namespace».Short (implode (lit "lookup")))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v3")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v3")))]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v2")))])])])],
            Ident («namespace».Short (implode (lit "v7")))])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "misc_anub"))),
                App ListAppend
                  [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v6")))]],
            Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: from_wordProg_env_86 = write «word_unreach_merge_moves» word_unreach_merge_moves_v from_wordProg_env_85 -/
def from_wordProg_env_86 : sem_env v :=
  write (implode (lit "word_unreach_merge_moves")) word_unreach_merge_moves_v from_wordProg_env_85

/- HOL4: word_unreach_simpseq_v =
  Closure (merge_env from_wordProg_env_86 (merge_env reg_allocProg_env_149 init_env)) «v73»
    (Fun «v74»
       (Let (SOME «v72») (Con (SOME (Short «Seq_2»)) [Var (Short «v73»); Var (Short «v74»)])
          (If (App Equality [Var (Short «v74»); Con (SOME (Short «Skip_1»)) []]) (Var (Short «v73»))
             (Mat (Var (Short «v73»))
                [(Pcon (SOME (Short «Skip_1»)) [],Var (Short «v74»));
                 (Pcon (SOME (Short «Move»)) [Pvar «v8»; Pvar «v7»],
                  Mat (App Opapp [Var (Short «word_unreach_dest_seq_move»); Var (Short «v74»)])
                    [(Pcon (SOME (Short «None»)) [],Var (Short «v72»));
                     (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                      Mat (Var (Short «v6»))
                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                          Mat (Var (Short «v4»))
                            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                              Let (SOME «v1»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_unreach_merge_moves»); Var (Short «v7»)];
                                    Var (Short «v3»)])
                                (If (App Equality [Var (Short «v2»); Con (SOME (Short «Skip_1»)) []])
                                   (Con (SOME (Short «Move»))
                                      [App Opapp [App Opapp [Var (Short «max»); Var (Short «v8»)]; Var (Short «v5»)];
                                       Var (Short «v1»)])
                                   (Con (SOME (Short «Seq_2»))
                                      [Con (SOME (Short «Move»))
                                         [App Opapp [App Opapp [Var (Short «max»); Var (Short «v8»)]; Var (Short «v5»)];
                                          Var (Short «v1»)]; Var (Short «v2»)])))])])]);
                 (Pcon (SOME (Short «Inst_1»)) [Pvar «v9»],Var (Short «v72»));
                 (Pcon (SOME (Short «Assign»)) [Pvar «v11»; Pvar «v10»],Var (Short «v72»));
                 (Pcon (SOME (Short «Get»)) [Pvar «v13»; Pvar «v12»],Var (Short «v72»));
                 (Pcon (SOME (Short «Set_1»)) [Pvar «v15»; Pvar «v14»],Var (Short «v72»));
                 (Pcon (SOME (Short «Store_1»)) [Pvar «v17»; Pvar «v16»],Var (Short «v72»));
                 (Pcon (SOME (Short «Mustterminate»)) [Pvar «v18»],Var (Short «v72»));
                 (Pcon (SOME (Short «Call_1»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],Var (Short «v72»));
                 (Pcon (SOME (Short «Seq_2»)) [Pvar «v24»; Pvar «v23»],Var (Short «v72»));
                 (Pcon (SOME (Short «If»)) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                  Var (Short «v72»));
                 (Pcon (SOME (Short «Loop»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»],Var (Short «v72»));
                 (Pcon (SOME (Short «Alloc»)) [Pvar «v34»; Pvar «v33»],Var (Short «v72»));
                 (Pcon (SOME (Short «Storeconsts»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                  Var (Short «v72»)); (Pcon (SOME (Short «Raise»)) [Pvar «v40»],Var (Short «v73»));
                 (Pcon (SOME (Short «Return_1»)) [Pvar «v42»; Pvar «v41»],Var (Short «v73»));
                 (Pcon (SOME (Short «Break»)) [Pvar «v43»],Var (Short «v73»));
                 (Pcon (SOME (Short «Continue»)) [Pvar «v44»],Var (Short «v73»));
                 (Pcon (SOME (Short «Tick»)) [],Var (Short «v72»));
                 (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v47»; Pvar «v46»; Pvar «v45»],Var (Short «v72»));
                 (Pcon (SOME (Short «Locvalue»)) [Pvar «v49»; Pvar «v48»],Var (Short «v72»));
                 (Pcon (SOME (Short «Install»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»; Pvar «v52»; Pvar «v51»; Pvar «v50»],
                  Var (Short «v72»));
                 (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v57»; Pvar «v56»],Var (Short «v72»));
                 (Pcon (SOME (Short «Ffi»)) [Pvar «v63»; Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
                  Var (Short «v72»));
                 (Pcon (SOME (Short «Shareinst»)) [Pvar «v66»; Pvar «v65»; Pvar «v64»],Var (Short «v72»));
                 (Pcon (SOME (Short «Ptreq»)) [Pvar «v71»; Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»],
                  Var (Short «v72»))])))) -/
def word_unreach_simpseq_v : v :=
  Closure (merge_env from_wordProg_env_86 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v73"))
    (Fun (implode (lit "v74"))
      (Let (some (implode (lit "v72")))
        (Con (some («namespace».Short (implode (lit "Seq_2"))))
          [Ident («namespace».Short (implode (lit "v73"))), Ident («namespace».Short (implode (lit "v74")))])
        (ast.If
          (App Equality
            [Ident («namespace».Short (implode (lit "v74"))),
              Con (some («namespace».Short (implode (lit "Skip_1")))) []])
          (Ident («namespace».Short (implode (lit "v73"))))
          (Mat (Ident («namespace».Short (implode (lit "v73"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Ident («namespace».Short (implode (lit "v74")))),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "word_unreach_dest_seq_move"))),
                      Ident («namespace».Short (implode (lit "v74")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Ident («namespace».Short (implode (lit "v72")))),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Let (some (implode (lit "v1")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_unreach_merge_moves"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v3")))])
                                    (ast.If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "Skip_1")))) []])
                                      (Con (some («namespace».Short (implode (lit "Move"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "max"))),
                                                  Ident («namespace».Short (implode (lit "v8")))],
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v1")))])
                                      (Con (some («namespace».Short (implode (lit "Seq_2"))))
                                        [Con (some («namespace».Short (implode (lit "Move"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v2")))])))])])]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v9"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v18"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                    Pvar (implode (lit "v19"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                    Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v40"))],
                Ident («namespace».Short (implode (lit "v73")))),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                Ident («namespace».Short (implode (lit "v73")))),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v43"))],
                Ident («namespace».Short (implode (lit "v73")))),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v44"))],
                Ident («namespace».Short (implode (lit "v73")))),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53")),
                    Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62")), Pvar (implode (lit "v61")),
                    Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                Ident («namespace».Short (implode (lit "v72")))),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v71")), Pvar (implode (lit "v70")), Pvar (implode (lit "v69")),
                    Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                Ident («namespace».Short (implode (lit "v72"))))]))))

/- HOL4: from_wordProg_env_87 = write «word_unreach_simpseq» word_unreach_simpseq_v from_wordProg_env_86 -/
def from_wordProg_env_87 : sem_env v :=
  write (implode (lit "word_unreach_simpseq")) word_unreach_simpseq_v from_wordProg_env_86

/- HOL4: word_unreach_seq_assoc_right_v =
  Recclosure (merge_env from_wordProg_env_87 (merge_env reg_allocProg_env_149 init_env))
    [(«word_unreach_seq_assoc_right»,«v82»,
      Fun «v83»
        (Mat (Var (Short «v82»))
           [(Pcon (SOME (Short «Skip_1»)) [],Var (Short «v83»));
            (Pcon (SOME (Short «Move»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Move»)) [Var (Short «v2»); Var (Short «v1»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Inst_1»)) [Pvar «v3»],
             App Opapp
               [App Opapp [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Inst_1»)) [Var (Short «v3»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v5»; Pvar «v4»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Assign»)) [Var (Short «v5»); Var (Short «v4»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Get»)) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Get»)) [Var (Short «v7»); Var (Short «v6»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Set_1»)) [Pvar «v9»; Pvar «v8»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Set_1»)) [Var (Short «v9»); Var (Short «v8»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Store_1»)) [Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Store_1»)) [Var (Short «v11»); Var (Short «v10»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Mustterminate»)) [Pvar «v12»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Mustterminate»))
                     [App Opapp
                        [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v12»)];
                         Con (SOME (Short «Skip_1»)) []]]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Call_1»)) [Pvar «v32»; Pvar «v31»; Pvar «v30»; Pvar «v29»],
             Mat (Var (Short «v32»))
               [(Pcon (SOME (Short «None»)) [],
                 Con (SOME (Short «Call_1»))
                   [Var (Short «v32»); Var (Short «v31»); Var (Short «v30»); Var (Short «v29»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v28»],
                 Mat (Var (Short «v28»))
                   [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                     Mat (Var (Short «v26»))
                       [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                         Mat (Var (Short «v24»))
                           [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                             Mat (Var (Short «v22»))
                               [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «word_unreach_simpseq»);
                                       Con (SOME (Short «Call_1»))
                                         [Con (SOME (Short «Some»))
                                            [Con NONE
                                               [Var (Short «v27»);
                                                Con NONE
                                                  [Var (Short «v25»);
                                                   Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «word_unreach_seq_assoc_right»);
                                                            Var (Short «v23»)]; Con (SOME (Short «Skip_1»)) []];
                                                      Con NONE [Var (Short «v21»); Var (Short «v20»)]]]]];
                                          Var (Short «v31»); Var (Short «v30»);
                                          Mat (Var (Short «v29»))
                                            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                                             (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                                              Mat (Var (Short «v19»))
                                                [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                                                  Mat (Var (Short «v17»))
                                                    [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                                      Mat (Var (Short «v15»))
                                                        [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                          Con (SOME (Short «Some»))
                                                            [Con NONE
                                                               [Var (Short «v18»);
                                                                Con NONE
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «word_unreach_seq_assoc_right»);
                                                                         Var (Short «v16»)];
                                                                      Con (SOME (Short «Skip_1»)) []];
                                                                   Con NONE [Var (Short «v14»); Var (Short «v13»)]]]])])])])]]];
                                    Var (Short «v83»)])])])])])]);
            (Pcon (SOME (Short «Seq_2»)) [Pvar «v34»; Pvar «v33»],
             App Opapp
               [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v34»)];
                App Opapp [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v33»)]; Var (Short «v83»)]]);
            (Pcon (SOME (Short «If»)) [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «If»))
                     [Var (Short «v39»); Var (Short «v38»); Var (Short «v37»);
                      App Opapp
                        [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v36»)];
                         Con (SOME (Short «Skip_1»)) []];
                      App Opapp
                        [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v35»)];
                         Con (SOME (Short «Skip_1»)) []]]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Loop»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Loop»))
                     [Var (Short «v42»);
                      App Opapp
                        [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v41»)];
                         Con (SOME (Short «Skip_1»)) []]; Var (Short «v40»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Alloc»)) [Pvar «v44»; Pvar «v43»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Alloc»)) [Var (Short «v44»); Var (Short «v43»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Storeconsts»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Storeconsts»))
                     [Var (Short «v49»); Var (Short «v48»); Var (Short «v47»); Var (Short «v46»); Var (Short «v45»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Raise»)) [Pvar «v50»],
             App Opapp
               [App Opapp [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Raise»)) [Var (Short «v50»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Return_1»)) [Pvar «v52»; Pvar «v51»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Return_1»)) [Var (Short «v52»); Var (Short «v51»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Break»)) [Pvar «v53»],
             App Opapp
               [App Opapp [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Break»)) [Var (Short «v53»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Continue»)) [Pvar «v54»],
             App Opapp
               [App Opapp [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Continue»)) [Var (Short «v54»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Tick»)) [],
             App Opapp [App Opapp [Var (Short «word_unreach_simpseq»); Con (SOME (Short «Tick»)) []]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Opcurrheap»)) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Opcurrheap»)) [Var (Short «v57»); Var (Short «v56»); Var (Short «v55»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Locvalue»)) [Pvar «v59»; Pvar «v58»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Locvalue»)) [Var (Short «v59»); Var (Short «v58»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Install»)) [Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»; Pvar «v60»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Install»))
                     [Var (Short «v65»); Var (Short «v64»); Var (Short «v63»); Var (Short «v62»); Var (Short «v61»);
                      Var (Short «v60»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Databufferwrite»)) [Pvar «v67»; Pvar «v66»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Databufferwrite»)) [Var (Short «v67»); Var (Short «v66»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Ffi»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»; Pvar «v68»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Ffi»))
                     [Var (Short «v73»); Var (Short «v72»); Var (Short «v71»); Var (Short «v70»); Var (Short «v69»);
                      Var (Short «v68»)]]; Var (Short «v83»)]);
            (Pcon (SOME (Short «Shareinst»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Shareinst»)) [Var (Short «v76»); Var (Short «v75»); Var (Short «v74»)]];
                Var (Short «v83»)]);
            (Pcon (SOME (Short «Ptreq»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»; Pvar «v78»; Pvar «v77»],
             App Opapp
               [App Opapp
                  [Var (Short «word_unreach_simpseq»);
                   Con (SOME (Short «Ptreq»))
                     [Var (Short «v81»); Var (Short «v80»); Var (Short «v79»); Var (Short «v78»); Var (Short «v77»)]];
                Var (Short «v83»)])]))] «word_unreach_seq_assoc_right» -/
def word_unreach_seq_assoc_right_v : v :=
  Recclosure (merge_env from_wordProg_env_87 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_unreach_seq_assoc_right"), implode (lit "v82"),
        Fun (implode (lit "v83"))
          (Mat (Ident («namespace».Short (implode (lit "v82"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip_1")))) [],
                Ident («namespace».Short (implode (lit "v83")))),
              (Pcon (some («namespace».Short (implode (lit "Move"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Move"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Inst_1")))) [Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Inst_1"))))
                          [Ident («namespace».Short (implode (lit "v3")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Assign"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Assign"))))
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Get"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Get"))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Ident («namespace».Short (implode (lit "v6")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Set_1"))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Set_1"))))
                          [Ident («namespace».Short (implode (lit "v9"))),
                            Ident («namespace».Short (implode (lit "v8")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Store_1"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Store_1"))))
                          [Ident («namespace».Short (implode (lit "v11"))),
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Mustterminate")))) [Pvar (implode (lit "v12"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Mustterminate"))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []]]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Call_1"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30")),
                    Pvar (implode (lit "v29"))],
                Mat (Ident («namespace».Short (implode (lit "v32"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Call_1"))))
                        [Ident («namespace».Short (implode (lit "v32"))),
                          Ident («namespace».Short (implode (lit "v31"))),
                          Ident («namespace».Short (implode (lit "v30"))),
                          Ident («namespace».Short (implode (lit "v29")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v28"))],
                      Mat (Ident («namespace».Short (implode (lit "v28"))))
                        [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                            Mat (Ident («namespace».Short (implode (lit "v26"))))
                              [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                  Mat (Ident («namespace».Short (implode (lit "v24"))))
                                    [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                                        Mat (Ident («namespace».Short (implode (lit "v22"))))
                                          [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                                                      Con (some («namespace».Short (implode (lit "Call_1"))))
                                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con none
                                                                [Ident («namespace».Short (implode (lit "v27"))),
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v25"))),
                                                                      Con none
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "word_unreach_seq_assoc_right"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v23")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Skip_1"))))
                                                                                []],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v21"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v20")))]]]]],
                                                          Ident («namespace».Short (implode (lit "v31"))),
                                                          Ident («namespace».Short (implode (lit "v30"))),
                                                          Mat (Ident («namespace».Short (implode (lit "v29"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                                Con (some («namespace».Short (implode (lit "None"))))
                                                                  []),
                                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                                  [Pvar (implode (lit "v19"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v18")),
                                                                          Pvar (implode (lit "v17"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v17"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v16")),
                                                                                Pvar (implode (lit "v15"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v15"))))
                                                                              [(Pcon none
                                                                                    [Pvar (implode (lit "v14")),
                                                                                      Pvar (implode (lit "v13"))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Con none
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v18"))),
                                                                                          Con none
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "word_unreach_seq_assoc_right"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v16")))],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Skip_1"))))
                                                                                                    []],
                                                                                              Con none
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v14"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v13")))]]]])])])])]]],
                                                  Ident («namespace».Short (implode (lit "v83")))])])])])])]),
              (Pcon (some («namespace».Short (implode (lit "Seq_2"))))
                  [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                        Ident («namespace».Short (implode (lit "v34")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                            Ident («namespace».Short (implode (lit "v33")))],
                        Ident («namespace».Short (implode (lit "v83")))]]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37")),
                    Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "If"))))
                          [Ident («namespace».Short (implode (lit "v39"))),
                            Ident («namespace».Short (implode (lit "v38"))),
                            Ident («namespace».Short (implode (lit "v37"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                                    Ident («namespace».Short (implode (lit "v36")))],
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                                    Ident («namespace».Short (implode (lit "v35")))],
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []]]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Loop"))))
                  [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Loop"))))
                          [Ident («namespace».Short (implode (lit "v42"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
                                    Ident («namespace».Short (implode (lit "v41")))],
                                Con (some («namespace».Short (implode (lit "Skip_1")))) []],
                            Ident («namespace».Short (implode (lit "v40")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Alloc"))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Alloc"))))
                          [Ident («namespace».Short (implode (lit "v44"))),
                            Ident («namespace».Short (implode (lit "v43")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Storeconsts"))))
                  [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47")),
                    Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Storeconsts"))))
                          [Ident («namespace».Short (implode (lit "v49"))),
                            Ident («namespace».Short (implode (lit "v48"))),
                            Ident («namespace».Short (implode (lit "v47"))),
                            Ident («namespace».Short (implode (lit "v46"))),
                            Ident («namespace».Short (implode (lit "v45")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Raise")))) [Pvar (implode (lit "v50"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Raise"))))
                          [Ident («namespace».Short (implode (lit "v50")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Return_1"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Return_1"))))
                          [Ident («namespace».Short (implode (lit "v52"))),
                            Ident («namespace».Short (implode (lit "v51")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Break")))) [Pvar (implode (lit "v53"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Break"))))
                          [Ident («namespace».Short (implode (lit "v53")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Continue")))) [Pvar (implode (lit "v54"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Continue"))))
                          [Ident («namespace».Short (implode (lit "v54")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Tick")))) [],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Tick")))) []],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Opcurrheap"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Opcurrheap"))))
                          [Ident («namespace».Short (implode (lit "v57"))),
                            Ident («namespace».Short (implode (lit "v56"))),
                            Ident («namespace».Short (implode (lit "v55")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Locvalue"))))
                  [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Locvalue"))))
                          [Ident («namespace».Short (implode (lit "v59"))),
                            Ident («namespace».Short (implode (lit "v58")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Install"))))
                  [Pvar (implode (lit "v65")), Pvar (implode (lit "v64")), Pvar (implode (lit "v63")),
                    Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Install"))))
                          [Ident («namespace».Short (implode (lit "v65"))),
                            Ident («namespace».Short (implode (lit "v64"))),
                            Ident («namespace».Short (implode (lit "v63"))),
                            Ident («namespace».Short (implode (lit "v62"))),
                            Ident («namespace».Short (implode (lit "v61"))),
                            Ident («namespace».Short (implode (lit "v60")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Databufferwrite"))))
                  [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Databufferwrite"))))
                          [Ident («namespace».Short (implode (lit "v67"))),
                            Ident («namespace».Short (implode (lit "v66")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Ffi"))))
                  [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71")),
                    Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Ffi"))))
                          [Ident («namespace».Short (implode (lit "v73"))),
                            Ident («namespace».Short (implode (lit "v72"))),
                            Ident («namespace».Short (implode (lit "v71"))),
                            Ident («namespace».Short (implode (lit "v70"))),
                            Ident («namespace».Short (implode (lit "v69"))),
                            Ident («namespace».Short (implode (lit "v68")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Shareinst"))))
                  [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Shareinst"))))
                          [Ident («namespace».Short (implode (lit "v76"))),
                            Ident («namespace».Short (implode (lit "v75"))),
                            Ident («namespace».Short (implode (lit "v74")))]],
                    Ident («namespace».Short (implode (lit "v83")))]),
              (Pcon (some («namespace».Short (implode (lit "Ptreq"))))
                  [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79")),
                    Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "word_unreach_simpseq"))),
                        Con (some («namespace».Short (implode (lit "Ptreq"))))
                          [Ident («namespace».Short (implode (lit "v81"))),
                            Ident («namespace».Short (implode (lit "v80"))),
                            Ident («namespace».Short (implode (lit "v79"))),
                            Ident («namespace».Short (implode (lit "v78"))),
                            Ident («namespace».Short (implode (lit "v77")))]],
                    Ident («namespace».Short (implode (lit "v83")))])]))]
    (implode (lit "word_unreach_seq_assoc_right"))

/- HOL4: from_wordProg_env_88 = write «word_unreach_seq_assoc_right» word_unreach_seq_assoc_right_v from_wordProg_env_87 -/
def from_wordProg_env_88 : sem_env v :=
  write (implode (lit "word_unreach_seq_assoc_right")) word_unreach_seq_assoc_right_v from_wordProg_env_87

/- HOL4: word_unreach_remove_unreach_v =
  Closure (merge_env from_wordProg_env_88 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Short «word_unreach_seq_assoc_right»); Var (Short «v1»)]; Con (SOME (Short «Skip_1»)) []]) -/
def word_unreach_remove_unreach_v : v :=
  Closure (merge_env from_wordProg_env_88 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "word_unreach_seq_assoc_right"))),
            Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "Skip_1")))) []])

/- HOL4: from_wordProg_env_89 = write «word_unreach_remove_unreach» word_unreach_remove_unreach_v from_wordProg_env_88 -/
def from_wordProg_env_89 : sem_env v :=
  write (implode (lit "word_unreach_remove_unreach")) word_unreach_remove_unreach_v from_wordProg_env_88

/- HOL4: word_simp_const_fp_inst_cs_v =
  Closure (merge_env from_wordProg_env_89 (merge_env reg_allocProg_env_149 init_env)) «v90»
    (Fun «v91»
       (Fun «v92»
          (Mat (Var (Short «v91»))
             [(Pcon (SOME (Short «Skip»)) [],Var (Short «v92»));
              (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
               App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v2»)]; Var (Short «v92»)]);
              (Pcon (SOME (Short «Arith»)) [Pvar «v43»],
               Mat (Var (Short «v43»))
                 [(Pcon (SOME (Short «Binop»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v5»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Shift_1»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v9»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Div_1»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v13»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Longmul»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v17»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v16»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Longdiv»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v22»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v21»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Addcarry»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v23»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v26»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Addoverflow»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v27»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v30»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Suboverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v31»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v34»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Imul»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v35»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v38»)]; Var (Short «v92»)]]);
                  (Pcon (SOME (Short «Idiv»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                   App Opapp
                     [App Opapp [Var (Short «delete_1»); Var (Short «v42»)];
                      App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v41»)]; Var (Short «v92»)]])]);
              (Pcon (SOME (Short «Mem»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»],
               Mat (Var (Short «v46»))
                 [(Pcon (SOME (Short «Load»)) [],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v45»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Load8»)) [],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v45»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Load16»)) [],Var (Short «v92»));
                  (Pcon (SOME (Short «Load32»)) [],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v45»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Store»)) [],Var (Short «v92»));
                  (Pcon (SOME (Short «Store8»)) [],Var (Short «v92»));
                  (Pcon (SOME (Short «Store16»)) [],Var (Short «v92»));
                  (Pcon (SOME (Short «Store32»)) [],Var (Short «v92»))]);
              (Pcon (SOME (Short «Fp»)) [Pvar «v89»],
               Mat (Var (Short «v89»))
                 [(Pcon (SOME (Short «Fpless»)) [Pvar «v49»; Pvar «v48»; Pvar «v47»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v49»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Fplessequal»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v52»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Fpequal»)) [Pvar «v55»; Pvar «v54»; Pvar «v53»],
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v55»)]; Var (Short «v92»)]);
                  (Pcon (SOME (Short «Fpabs»)) [Pvar «v57»; Pvar «v56»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpneg»)) [Pvar «v59»; Pvar «v58»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpsqrt»)) [Pvar «v61»; Pvar «v60»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpadd»)) [Pvar «v64»; Pvar «v63»; Pvar «v62»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpsub»)) [Pvar «v67»; Pvar «v66»; Pvar «v65»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpmul»)) [Pvar «v70»; Pvar «v69»; Pvar «v68»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpdiv»)) [Pvar «v73»; Pvar «v72»; Pvar «v71»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpfma»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpmov»)) [Pvar «v78»; Pvar «v77»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpmovtoreg»)) [Pvar «v81»; Pvar «v80»; Pvar «v79»],
                   If (App (Test Equal IntT) [Var (Short «v90»); Lit (IntLit 64)])
                     (App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v81»)]; Var (Short «v92»)])
                     (App Opapp
                        [App Opapp [Var (Short «delete_1»); Var (Short «v80»)];
                         App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v81»)]; Var (Short «v92»)]]));
                  (Pcon (SOME (Short «Fpmovfromreg»)) [Pvar «v84»; Pvar «v83»; Pvar «v82»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fptoint»)) [Pvar «v86»; Pvar «v85»],Var (Short «v92»));
                  (Pcon (SOME (Short «Fpfromint»)) [Pvar «v88»; Pvar «v87»],Var (Short «v92»))])]))) -/
def word_simp_const_fp_inst_cs_v : v :=
  Closure (merge_env from_wordProg_env_89 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v90"))
    (Fun (implode (lit "v91"))
      (Fun (implode (lit "v92"))
        (Mat (Ident («namespace».Short (implode (lit "v91"))))
          [(Pcon (some («namespace».Short (implode (lit "Skip")))) [], Ident («namespace».Short (implode (lit "v92")))),
            (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "delete_1"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v92")))]),
            (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v43"))],
              Mat (Ident («namespace».Short (implode (lit "v43"))))
                [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                        Pvar (implode (lit "v3"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                        Pvar (implode (lit "v7"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v9")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                      [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v13")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                      [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                        Pvar (implode (lit "v14"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                        Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v22")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v21")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                        Pvar (implode (lit "v23"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v23")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v26")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                      [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                        Pvar (implode (lit "v27"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v27")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v30")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                      [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                        Pvar (implode (lit "v31"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v31")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v34")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Imul"))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                        Pvar (implode (lit "v35"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v35")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v38")))],
                            Ident («namespace».Short (implode (lit "v92")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                      [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                        Pvar (implode (lit "v39"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v42")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v41")))],
                            Ident («namespace».Short (implode (lit "v92")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Mem"))))
                [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
              Mat (Ident («namespace».Short (implode (lit "v46"))))
                [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v45")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v45")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v45")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                    Ident («namespace».Short (implode (lit "v92"))))]),
            (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v89"))],
              Mat (Ident («namespace».Short (implode (lit "v89"))))
                [(Pcon (some («namespace».Short (implode (lit "Fpless"))))
                      [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v49")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fplessequal"))))
                      [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v52")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpequal"))))
                      [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v55")))],
                        Ident («namespace».Short (implode (lit "v92")))]),
                  (Pcon (some («namespace».Short (implode (lit "Fpabs"))))
                      [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpneg"))))
                      [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpsqrt"))))
                      [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpadd"))))
                      [Pvar (implode (lit "v64")), Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpsub"))))
                      [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpmul"))))
                      [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpdiv"))))
                      [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpfma"))))
                      [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpmov"))))
                      [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovtoreg"))))
                      [Pvar (implode (lit "v81")), Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                    ast.If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v90"))), Lit (IntLit (int_of_num 64))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v81")))],
                          Ident («namespace».Short (implode (lit "v92")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "delete_1"))),
                              Ident («namespace».Short (implode (lit "v80")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "delete_1"))),
                                  Ident («namespace».Short (implode (lit "v81")))],
                              Ident («namespace».Short (implode (lit "v92")))]])),
                  (Pcon (some («namespace».Short (implode (lit "Fpmovfromreg"))))
                      [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fptoint"))))
                      [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                    Ident («namespace».Short (implode (lit "v92")))),
                  (Pcon (some («namespace».Short (implode (lit "Fpfromint"))))
                      [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                    Ident («namespace».Short (implode (lit "v92"))))])])))

/- HOL4: from_wordProg_env_90 = write «word_simp_const_fp_inst_cs» word_simp_const_fp_inst_cs_v from_wordProg_env_89 -/
def from_wordProg_env_90 : sem_env v :=
  write (implode (lit "word_simp_const_fp_inst_cs")) word_simp_const_fp_inst_cs_v from_wordProg_env_89

/- HOL4: word_simp_int_op_v =
  Closure (merge_env from_wordProg_env_90 (merge_env reg_allocProg_env_149 init_env)) «v9»
    (Fun «v10»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Short «Add»)) [],
            Con (SOME (Short «Some»))
              [App Opapp
                 [App Opapp
                    [App Opapp
                       [Var (Long «List» (Short «foldr»));
                        Fun «v2» (Fun «v1» (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]))];
                     Lit (IntLit 0)]; Var (Short «v10»)]]);
           (Pcon (SOME (Short «Sub»)) [],
            Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                Mat (Var (Short «v7»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                    Mat (Var (Short «v5»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Con (SOME (Short «Some»)) [App (Arith Sub IntT) [Var (Short «v8»); Var (Short «v6»)]]);
                       (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «None»)) [])])])]);
           (Pcon (SOME (Short «And»)) [],
            Con (SOME (Short «Some»))
              [App Opapp
                 [App Opapp
                    [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «int_bitwise_int_and»)];
                     Lit (IntLit (-1))]; Var (Short «v10»)]]);
           (Pcon (SOME (Short «Or»)) [],
            Con (SOME (Short «Some»))
              [App Opapp
                 [App Opapp
                    [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «int_bitwise_int_or»)]; Lit (IntLit 0)];
                  Var (Short «v10»)]]);
           (Pcon (SOME (Short «Xor»)) [],
            Con (SOME (Short «Some»))
              [App Opapp
                 [App Opapp
                    [App Opapp [Var (Long «List» (Short «foldr»)); Var (Short «int_bitwise_int_xor»)]; Lit (IntLit 0)];
                  Var (Short «v10»)]])])) -/
def word_simp_int_op_v : v :=
  Closure (merge_env from_wordProg_env_90 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                            Fun (implode (lit "v2"))
                              (Fun (implode (lit "v1"))
                                (App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]))],
                        Lit (IntLit (int_of_num 0))],
                    Ident («namespace».Short (implode (lit "v10")))]]),
          (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
            Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                        Mat (Ident («namespace».Short (implode (lit "v5"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [App (Arith ast.Sub IntT)
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Ident («namespace».Short (implode (lit "v6")))]]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                              Con (some («namespace».Short (implode (lit "None")))) [])])])]),
          (Pcon (some («namespace».Short (implode (lit "And")))) [],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                            Ident («namespace».Short (implode (lit "int_bitwise_int_and")))],
                        Lit (IntLit (-int_of_num 1))],
                    Ident («namespace».Short (implode (lit "v10")))]]),
          (Pcon (some («namespace».Short (implode (lit "Or")))) [],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                            Ident («namespace».Short (implode (lit "int_bitwise_int_or")))],
                        Lit (IntLit (int_of_num 0))],
                    Ident («namespace».Short (implode (lit "v10")))]]),
          (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
            Con (some («namespace».Short (implode (lit "Some"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                            Ident («namespace».Short (implode (lit "int_bitwise_int_xor")))],
                        Lit (IntLit (int_of_num 0))],
                    Ident («namespace».Short (implode (lit "v10")))]])]))

/- HOL4: from_wordProg_env_91 = write «word_simp_int_op» word_simp_int_op_v from_wordProg_env_90 -/
def from_wordProg_env_91 : sem_env v :=
  write (implode (lit "word_simp_int_op")) word_simp_int_op_v from_wordProg_env_90

/- HOL4: word_simp_int_unsigned_v =
  Closure (merge_env from_wordProg_env_91 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (App (Arith (Mod RoundDown) IntT)
          [Var (Short «v2»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v1»)]])) -/
def word_simp_int_unsigned_v : v :=
  Closure (merge_env from_wordProg_env_91 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (Arith (ast.Mod RoundDown) IntT)
        [Ident («namespace».Short (implode (lit "v2"))),
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: from_wordProg_env_92 = write «word_simp_int_unsigned» word_simp_int_unsigned_v from_wordProg_env_91 -/
def from_wordProg_env_92 : sem_env v :=
  write (implode (lit "word_simp_int_unsigned")) word_simp_int_unsigned_v from_wordProg_env_91

/- HOL4: word_simp_int_signed_v =
  Closure (merge_env from_wordProg_env_92 (merge_env reg_allocProg_env_149 init_env)) «v2»
    (Fun «v3»
       (Let (SOME «v1»)
          (App Opapp [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v2»)]; Var (Short «v3»)])
          (If
             (App (Test (Compare Lt) IntT)
                [Var (Short «v1»);
                 App Opapp
                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))]]) (Var (Short «v1»))
             (App (Arith Sub IntT)
                [Var (Short «v1»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v2»)]])))) -/
def word_simp_int_signed_v : v :=
  Closure (merge_env from_wordProg_env_92 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v1")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        (ast.If
          (App (Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))),
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])
          (Ident («namespace».Short (implode (lit "v1"))))
          (App (Arith ast.Sub IntT)
            [Ident («namespace».Short (implode (lit "v1"))),
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Ident («namespace».Short (implode (lit "v2")))]]))))

/- HOL4: from_wordProg_env_93 = write «word_simp_int_signed» word_simp_int_signed_v from_wordProg_env_92 -/
def from_wordProg_env_93 : sem_env v :=
  write (implode (lit "word_simp_int_signed")) word_simp_int_signed_v from_wordProg_env_92

/- HOL4: word_simp_int_sh_v =
  Closure (merge_env from_wordProg_env_93 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v7»
       (Fun «v5»
          (Fun «v6»
             (Let (SOME «v3»)
                (App Opapp [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v4»)]; Var (Short «v6»)])
                (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
                   (Con (SOME (Short «Some»)) [Var (Short «v5»)])
                   (If (App (Test (Compare Leq) IntT) [Var (Short «v4»); Var (Short «v3»)])
                      (Con (SOME (Short «None»)) [])
                      (Let (SOME «v2») (App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v3»)])
                         (Mat (Var (Short «v7»))
                            [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],
                              Con (SOME (Short «Some»)) [App (Arith Mul IntT) [Var (Short «v5»); Var (Short «v2»)]]);
                             (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],
                              Con (SOME (Short «Some»))
                                [App (Arith (Div RoundDown) IntT)
                                   [App Opapp
                                      [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v4»)];
                                       Var (Short «v5»)]; Var (Short «v2»)]]);
                             (Pcon (SOME (Long «Ast» (Short «Asr»))) [],
                              Con (SOME (Short «Some»))
                                [App (Arith (Div RoundDown) IntT)
                                   [App Opapp
                                      [App Opapp [Var (Short «word_simp_int_signed»); Var (Short «v4»)];
                                       Var (Short «v5»)]; Var (Short «v2»)]]);
                             (Pcon (SOME (Long «Ast» (Short «Ror»))) [],
                              Let (SOME «v1»)
                                (App Opapp
                                   [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v4»)];
                                    Var (Short «v5»)])
                                (Con (SOME (Short «Some»))
                                   [App (Arith Add IntT)
                                      [App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)];
                                       App (Arith Mul IntT)
                                         [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Var (Short «v2»)];
                                          App Opapp
                                            [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                             Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v4»); Var (Short «v3»)])
                                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                  (Lit (IntLit 0)) (Var (Short «k»)))]]]]))])))))))) -/
def word_simp_int_sh_v : v :=
  Closure (merge_env from_wordProg_env_93 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Let (some (implode (lit "v3")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                    Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v6")))])
            (ast.If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v5")))])
              (ast.If
                (App (Test (Compare Leq) IntT)
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Let (some (implode (lit "v2")))
                  (App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                      Ident («namespace».Short (implode (lit "v3")))])
                  (Mat (Ident («namespace».Short (implode (lit "v7"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App (Arith ast.Mul IntT)
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v2")))]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr")))))
                          [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App (Arith (ast.Div RoundDown) IntT)
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v2")))]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr")))))
                          [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [App (Arith (ast.Div RoundDown) IntT)
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_simp_int_signed"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v2")))]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror")))))
                          [],
                        Let (some (implode (lit "v1")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v5")))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [App (Arith ast.Add IntT)
                                [App (Arith (ast.Div RoundDown) IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  App (Arith ast.Mul IntT)
                                    [App (Arith (ast.Mod RoundDown) IntT)
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "exp"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Ident («namespace».Short (implode (lit "v3")))])
                                            (ast.If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))]]]]))]))))))))

/- HOL4: from_wordProg_env_94 = write «word_simp_int_sh» word_simp_int_sh_v from_wordProg_env_93 -/
def from_wordProg_env_94 : sem_env v :=
  write (implode (lit "word_simp_int_sh")) word_simp_int_sh_v from_wordProg_env_93

/- HOL4: word_simp_int_cmp_v =
  Closure (merge_env from_wordProg_env_94 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Fun «v6»
             (Let (SOME «v2»)
                (App Opapp [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v3»)]; Var (Short «v5»)])
                (Let (SOME «v1»)
                   (App Opapp [App Opapp [Var (Short «word_simp_int_unsigned»); Var (Short «v3»)]; Var (Short «v6»)])
                   (Mat (Var (Short «v4»))
                      [(Pcon (SOME (Short «Equal_1»)) [],App (Test Equal IntT) [Var (Short «v2»); Var (Short «v1»)]);
                       (Pcon (SOME (Short «Lower»)) [],App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)]);
                       (Pcon (SOME (Short «Less_1»)) [],
                        App (Test (Compare Lt) IntT)
                          [App Opapp
                             [App Opapp [Var (Short «word_simp_int_signed»); Var (Short «v3»)]; Var (Short «v5»)];
                           App Opapp
                             [App Opapp [Var (Short «word_simp_int_signed»); Var (Short «v3»)]; Var (Short «v6»)]]);
                       (Pcon (SOME (Short «Test»)) [],
                        App (Test Equal IntT)
                          [App Opapp [App Opapp [Var (Short «int_bitwise_int_and»); Var (Short «v2»)]; Var (Short «v1»)];
                           Lit (IntLit 0)]);
                       (Pcon (SOME (Short «Notequal»)) [],
                        App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v2»); Var (Short «v1»)]]);
                       (Pcon (SOME (Short «Notlower»)) [],
                        App (Arith Not BoolT) [App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)]]);
                       (Pcon (SOME (Short «Notless»)) [],
                        App (Arith Not BoolT)
                          [App (Test (Compare Lt) IntT)
                             [App Opapp
                                [App Opapp [Var (Short «word_simp_int_signed»); Var (Short «v3»)]; Var (Short «v5»)];
                              App Opapp
                                [App Opapp [Var (Short «word_simp_int_signed»); Var (Short «v3»)]; Var (Short «v6»)]]]);
                       (Pcon (SOME (Short «Nottest»)) [],
                        App (Arith Not BoolT)
                          [App (Test Equal IntT)
                             [App Opapp
                                [App Opapp [Var (Short «int_bitwise_int_and»); Var (Short «v2»)]; Var (Short «v1»)];
                              Lit (IntLit 0)]])])))))) -/
def word_simp_int_cmp_v : v :=
  Closure (merge_env from_wordProg_env_94 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Let (some (implode (lit "v2")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v5")))])
            (Let (some (implode (lit "v1")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "word_simp_int_unsigned"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v6")))])
              (Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
                    App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
                    App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
                    App (Test (Compare Lt) IntT)
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_int_signed"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_int_signed"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v6")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Test")))) [],
                    App (Test ast.Equal IntT)
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "int_bitwise_int_and"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
                    App (Arith ast.Not BoolT)
                      [App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
                    App (Arith ast.Not BoolT)
                      [App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]),
                  (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
                    App (Arith ast.Not BoolT)
                      [App (Test (Compare Lt) IntT)
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_simp_int_signed"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v5")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_simp_int_signed"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v6")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
                    App (Arith ast.Not BoolT)
                      [App (Test ast.Equal IntT)
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "int_bitwise_int_and"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))],
                            Lit (IntLit (int_of_num 0))]])]))))))

/- HOL4: from_wordProg_env_95 = write «word_simp_int_cmp» word_simp_int_cmp_v from_wordProg_env_94 -/
def from_wordProg_env_95 : sem_env v :=
  write (implode (lit "word_simp_int_cmp")) word_simp_int_cmp_v from_wordProg_env_94

/- HOL4: word_simp_const_fp_move_cs_v =
  Recclosure (merge_env from_wordProg_env_95 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_const_fp_move_cs»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Mat (Con NONE [Var (Short «v8»); Var (Short «v9»)])
              [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3») (App Opapp [Var (Short «fst»); Var (Short «v5»)])
                      (Let (SOME «v1»)
                         (Mat
                            (App Opapp
                               [App Opapp [Var (Short «sptree_lookup»); App Opapp [Var (Short «snd»); Var (Short «v5»)]];
                                Var (Short «v7»)])
                            [(Pcon (SOME (Short «None»)) [],
                              App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v3»)]; Var (Short «v6»)]);
                             (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                              App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)]; Var (Short «v2»)];
                                 Var (Short «v6»)])])
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «word_simp_const_fp_move_cs»); Var (Short «v4»)];
                                Var (Short «v7»)]; Var (Short «v1»)])))])])))] «word_simp_const_fp_move_cs» -/
def word_simp_const_fp_move_cs_v : v :=
  Recclosure (merge_env from_wordProg_env_95 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_const_fp_move_cs"), implode (lit "v10"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v9")))])
              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v6")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Let (some (implode (lit "v3")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "fst"))),
                              Ident («namespace».Short (implode (lit "v5")))])
                          (Let (some (implode (lit "v1")))
                            (Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "snd"))),
                                          Ident («namespace».Short (implode (lit "v5")))]],
                                  Ident («namespace».Short (implode (lit "v7")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "delete_1"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v6")))]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v6")))])])
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "word_simp_const_fp_move_cs"))),
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v1")))])))])])))]
    (implode (lit "word_simp_const_fp_move_cs"))

/- HOL4: from_wordProg_env_96 = write «word_simp_const_fp_move_cs» word_simp_const_fp_move_cs_v from_wordProg_env_95 -/
def from_wordProg_env_96 : sem_env v :=
  write (implode (lit "word_simp_const_fp_move_cs")) word_simp_const_fp_move_cs_v from_wordProg_env_95

/- HOL4: word_simp_strip_const_v =
  Recclosure (merge_env from_wordProg_env_96 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_strip_const»,«v13»,
      Mat (Var (Short «v13»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
          Mat (Var (Short «v12»))
            [(Pcon (SOME (Short «Const_2»)) [Pvar «v2»],
              Mat (App Opapp [Var (Short «word_simp_strip_const»); Var (Short «v11»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])]);
             (Pcon (SOME (Short «Var_1»)) [Pvar «v3»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Lookup»)) [Pvar «v4»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Load_1»)) [Pvar «v5»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Op»)) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Shift_2»)) [Pvar «v10»; Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) [])])])]
    «word_simp_strip_const» -/
def word_simp_strip_const_v : v :=
  Recclosure (merge_env from_wordProg_env_96 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_strip_const"), implode (lit "v13"),
        Mat (Ident («namespace».Short (implode (lit "v13"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Mat (Ident («namespace».Short (implode (lit "v12"))))
                [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v2"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "word_simp_strip_const"))),
                          Ident («namespace».Short (implode (lit "v11")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])]),
                  (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v4"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v5"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Op"))))
                      [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])])])]
    (implode (lit "word_simp_strip_const"))

/- HOL4: from_wordProg_env_97 = write «word_simp_strip_const» word_simp_strip_const_v from_wordProg_env_96 -/
def from_wordProg_env_97 : sem_env v :=
  write (implode (lit "word_simp_strip_const")) word_simp_strip_const_v from_wordProg_env_96

/- HOL4: word_simp_const_fp_exp_v =
  Recclosure (merge_env from_wordProg_env_97 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_const_fp_exp»,«v37»,
      Fun «v38»
        (Fun «v39»
           (Mat (Var (Short «v38»))
              [(Pcon (SOME (Short «Const_2»)) [Pvar «v1»],Con (SOME (Short «Const_2»)) [Var (Short «v1»)]);
               (Pcon (SOME (Short «Var_1»)) [Pvar «v3»],
                Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v39»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Var_1»)) [Var (Short «v3»)]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con (SOME (Short «Const_2»)) [Var (Short «v2»)])]);
               (Pcon (SOME (Short «Lookup»)) [Pvar «v4»],Con (SOME (Short «Lookup»)) [Var (Short «v4»)]);
               (Pcon (SOME (Short «Load_1»)) [Pvar «v5»],Con (SOME (Short «Load_1»)) [Var (Short «v5»)]);
               (Pcon (SOME (Short «Op»)) [Pvar «v12»; Pvar «v11»],
                Let (SOME «v9»)
                  (App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         Fun «v10»
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v37»)];
                                  Var (Short «v10»)]; Var (Short «v39»)])]; Var (Short «v11»)])
                  (Mat (App Opapp [Var (Short «word_simp_strip_const»); Var (Short «v9»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Op»)) [Var (Short «v12»); Var (Short «v9»)]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                       Mat (App Opapp [App Opapp [Var (Short «word_simp_int_op»); Var (Short «v12»)]; Var (Short «v8»)])
                         [(Pcon (SOME (Short «None»)) [],
                           Con (SOME (Short «Op»))
                             [Var (Short «v12»);
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    Fun «v6» (Con (SOME (Short «Const_2»)) [Var (Short «v6»)])]; Var (Short «v8»)]]);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],Con (SOME (Short «Const_2»)) [Var (Short «v7»)])])]));
               (Pcon (SOME (Short «Shift_2»)) [Pvar «v36»; Pvar «v35»; Pvar «v34»],
                Let (SOME «v33»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v37»)]; Var (Short «v35»)];
                      Var (Short «v39»)])
                  (Let (SOME «v32»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «word_simp_const_fp_exp»); Var (Short «v37»)]; Var (Short «v34»)];
                         Var (Short «v39»)])
                     (Mat (Var (Short «v33»))
                        [(Pcon (SOME (Short «Const_2»)) [Pvar «v23»],
                          Mat (Var (Short «v32»))
                            [(Pcon (SOME (Short «Const_2»)) [Pvar «v14»],
                              Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «word_simp_int_sh»); Var (Short «v37»)];
                                          Var (Short «v36»)]; Var (Short «v23»)]; Var (Short «v14»)])
                                [(Pcon (SOME (Short «None»)) [],
                                  Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                                  Con (SOME (Short «Const_2»)) [Var (Short «v13»)])]);
                             (Pcon (SOME (Short «Var_1»)) [Pvar «v15»],
                              Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                             (Pcon (SOME (Short «Lookup»)) [Pvar «v16»],
                              Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                             (Pcon (SOME (Short «Load_1»)) [Pvar «v17»],
                              Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                             (Pcon (SOME (Short «Op»)) [Pvar «v19»; Pvar «v18»],
                              Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                             (Pcon (SOME (Short «Shift_2»)) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                              Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)])]);
                         (Pcon (SOME (Short «Var_1»)) [Pvar «v24»],
                          Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                         (Pcon (SOME (Short «Lookup»)) [Pvar «v25»],
                          Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                         (Pcon (SOME (Short «Load_1»)) [Pvar «v26»],
                          Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                         (Pcon (SOME (Short «Op»)) [Pvar «v28»; Pvar «v27»],
                          Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)]);
                         (Pcon (SOME (Short «Shift_2»)) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
                          Con (SOME (Short «Shift_2»)) [Var (Short «v36»); Var (Short «v33»); Var (Short «v32»)])])))])))]
    «word_simp_const_fp_exp» -/
def word_simp_const_fp_exp_v : v :=
  Recclosure (merge_env from_wordProg_env_97 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_const_fp_exp"), implode (lit "v37"),
        Fun (implode (lit "v38"))
          (Fun (implode (lit "v39"))
            (Mat (Ident («namespace».Short (implode (lit "v38"))))
              [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Const_2"))))
                    [Ident («namespace».Short (implode (lit "v1")))]),
                (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v3"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v39")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "Var_1"))))
                          [Ident («namespace».Short (implode (lit "v3")))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                        Con (some («namespace».Short (implode (lit "Const_2"))))
                          [Ident («namespace».Short (implode (lit "v2")))])]),
                (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "Lookup"))))
                    [Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v5"))],
                  Con (some («namespace».Short (implode (lit "Load_1"))))
                    [Ident («namespace».Short (implode (lit "v5")))]),
                (Pcon (some («namespace».Short (implode (lit "Op"))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Let (some (implode (lit "v9")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v10"))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                          Ident («namespace».Short (implode (lit "v37")))],
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v39")))])],
                        Ident («namespace».Short (implode (lit "v11")))])
                    (Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "word_simp_strip_const"))),
                          Ident («namespace».Short (implode (lit "v9")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "Op"))))
                            [Ident («namespace».Short (implode (lit "v12"))),
                              Ident («namespace».Short (implode (lit "v9")))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_simp_int_op"))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v8")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "Op"))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v6"))
                                              (Con (some («namespace».Short (implode (lit "Const_2"))))
                                                [Ident («namespace».Short (implode (lit "v6")))])],
                                        Ident («namespace».Short (implode (lit "v8")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                Con (some («namespace».Short (implode (lit "Const_2"))))
                                  [Ident («namespace».Short (implode (lit "v7")))])])])),
                (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                    [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                  Let (some (implode (lit "v33")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                Ident («namespace».Short (implode (lit "v37")))],
                            Ident («namespace».Short (implode (lit "v35")))],
                        Ident («namespace».Short (implode (lit "v39")))])
                    (Let (some (implode (lit "v32")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_const_fp_exp"))),
                                  Ident («namespace».Short (implode (lit "v37")))],
                              Ident («namespace».Short (implode (lit "v34")))],
                          Ident («namespace».Short (implode (lit "v39")))])
                      (Mat (Ident («namespace».Short (implode (lit "v33"))))
                        [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v23"))],
                            Mat (Ident («namespace».Short (implode (lit "v32"))))
                              [(Pcon (some («namespace».Short (implode (lit "Const_2")))) [Pvar (implode (lit "v14"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "word_simp_int_sh"))),
                                                    Ident («namespace».Short (implode (lit "v37")))],
                                                Ident («namespace».Short (implode (lit "v36")))],
                                            Ident («namespace».Short (implode (lit "v23")))],
                                        Ident («namespace».Short (implode (lit "v14")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "Shift_2"))))
                                          [Ident («namespace».Short (implode (lit "v36"))),
                                            Ident («namespace».Short (implode (lit "v33"))),
                                            Ident («namespace».Short (implode (lit "v32")))]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v13"))],
                                        Con (some («namespace».Short (implode (lit "Const_2"))))
                                          [Ident («namespace».Short (implode (lit "v13")))])]),
                                (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v15"))],
                                  Con (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32")))]),
                                (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v16"))],
                                  Con (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32")))]),
                                (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v17"))],
                                  Con (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32")))]),
                                (Pcon (some («namespace».Short (implode (lit "Op"))))
                                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                  Con (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32")))]),
                                (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")),
                                      Pvar (implode (lit "v20"))],
                                  Con (some («namespace».Short (implode (lit "Shift_2"))))
                                    [Ident («namespace».Short (implode (lit "v36"))),
                                      Ident («namespace».Short (implode (lit "v33"))),
                                      Ident («namespace».Short (implode (lit "v32")))])]),
                          (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v24"))],
                            Con (some («namespace».Short (implode (lit "Shift_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32")))]),
                          (Pcon (some («namespace».Short (implode (lit "Lookup")))) [Pvar (implode (lit "v25"))],
                            Con (some («namespace».Short (implode (lit "Shift_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load_1")))) [Pvar (implode (lit "v26"))],
                            Con (some («namespace».Short (implode (lit "Shift_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32")))]),
                          (Pcon (some («namespace».Short (implode (lit "Op"))))
                              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                            Con (some («namespace».Short (implode (lit "Shift_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32")))]),
                          (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                              [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                            Con (some («namespace».Short (implode (lit "Shift_2"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Ident («namespace».Short (implode (lit "v33"))),
                                Ident («namespace».Short (implode (lit "v32")))])])))])))]
    (implode (lit "word_simp_const_fp_exp"))

/- HOL4: from_wordProg_env_98 = write «word_simp_const_fp_exp» word_simp_const_fp_exp_v from_wordProg_env_97 -/
def from_wordProg_env_98 : sem_env v :=
  write (implode (lit "word_simp_const_fp_exp")) word_simp_const_fp_exp_v from_wordProg_env_97

/- HOL4: word_simp_smartseq_v =
  Closure (merge_env from_wordProg_env_98 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Fun «v2»
       (If (App Equality [Var (Short «v1»); Con (SOME (Short «Skip_1»)) []]) (Var (Short «v2»))
          (Con (SOME (Short «Seq_2»)) [Var (Short «v1»); Var (Short «v2»)]))) -/
def word_simp_smartseq_v : v :=
  Closure (merge_env from_wordProg_env_98 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (App Equality
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "Skip_1")))) []])
        (Ident («namespace».Short (implode (lit "v2"))))
        (Con (some («namespace».Short (implode (lit "Seq_2"))))
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_wordProg_env_99 = write «word_simp_smartseq» word_simp_smartseq_v from_wordProg_env_98 -/
def from_wordProg_env_99 : sem_env v :=
  write (implode (lit "word_simp_smartseq")) word_simp_smartseq_v from_wordProg_env_98

/- HOL4: word_simp_drop_consts_v =
  Recclosure (merge_env from_wordProg_env_99 (merge_env reg_allocProg_env_149 init_env))
    [(«word_simp_drop_consts»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Skip_1»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v4»)])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v4»)]; Var (Short «v2»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 App Opapp
                   [App Opapp
                      [Var (Short «word_simp_smartseq»);
                       App Opapp [App Opapp [Var (Short «word_simp_drop_consts»); Var (Short «v4»)]; Var (Short «v2»)]];
                    Con (SOME (Short «Assign»)) [Var (Short «v3»); Con (SOME (Short «Const_2»)) [Var (Short «v1»)]]])])]))]
    «word_simp_drop_consts» -/
def word_simp_drop_consts_v : v :=
  Recclosure (merge_env from_wordProg_env_99 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "word_simp_drop_consts"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Skip_1")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "word_simp_smartseq"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_simp_drop_consts"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v2")))]],
                          Con (some («namespace».Short (implode (lit "Assign"))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Con (some («namespace».Short (implode (lit "Const_2"))))
                                [Ident («namespace».Short (implode (lit "v1")))]]])])]))]
    (implode (lit "word_simp_drop_consts"))

/- HOL4: from_wordProg_env_100 = write «word_simp_drop_consts» word_simp_drop_consts_v from_wordProg_env_99 -/
def from_wordProg_env_100 : sem_env v :=
  write (implode (lit "word_simp_drop_consts")) word_simp_drop_consts_v from_wordProg_env_99

/- HOL4: sptree_filter_v_v =
  Recclosure (merge_env from_wordProg_env_100 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_filter_v»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
             If (App Opapp [Var (Short «v7»); Var (Short «v1»)]) (Con (SOME (Short «Ls»)) [Var (Short «v1»)])
               (Con (SOME (Short «Ln»)) []));
            (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp
                  [Var (Short «sptree_mk_bn»);
                   App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v3»)]];
                App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v2»)]]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             If (App Opapp [Var (Short «v7»); Var (Short «v5»)])
               (App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «sptree_mk_bs»);
                         App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v6»)]];
                      Var (Short «v5»)];
                   App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v4»)]])
               (App Opapp
                  [App Opapp
                     [Var (Short «sptree_mk_bn»);
                      App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v6»)]];
                   App Opapp [App Opapp [Var (Short «sptree_filter_v»); Var (Short «v7»)]; Var (Short «v4»)]]))]))]
    «sptree_filter_v» -/
def sptree_filter_v_v : v :=
  Recclosure (merge_env from_wordProg_env_100 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_filter_v"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                ast.If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Short (implode (lit "Ls")))) [Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Short (implode (lit "Ln")))) [])),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v3")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                ast.If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v5")))])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  Ident («namespace».Short (implode (lit "v6")))]],
                          Ident («namespace».Short (implode (lit "v5")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v4")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_filter_v"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v4")))]]))]))]
    (implode (lit "sptree_filter_v"))

/- HOL4: from_wordProg_env_101 = write «sptree_filter_v» sptree_filter_v_v from_wordProg_env_100 -/
def from_wordProg_env_101 : sem_env v :=
  write (implode (lit "sptree_filter_v")) sptree_filter_v_v from_wordProg_env_100

/- HOL4: word_simp_is_gc_const_v =
  Closure (merge_env from_wordProg_env_101 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (App (Test Equal IntT)
       [App Opapp [App Opapp [Var (Short «int_bitwise_int_and»); Var (Short «v1»)]; Lit (IntLit 1)]; Lit (IntLit 0)]) -/
def word_simp_is_gc_const_v : v :=
  Closure (merge_env from_wordProg_env_101 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "int_bitwise_int_and"))),
                Ident («namespace».Short (implode (lit "v1")))],
            Lit (IntLit (int_of_num 1))],
        Lit (IntLit (int_of_num 0))])

/- HOL4: from_wordProg_env_102 = write «word_simp_is_gc_const» word_simp_is_gc_const_v from_wordProg_env_101 -/
def from_wordProg_env_102 : sem_env v :=
  write (implode (lit "word_simp_is_gc_const")) word_simp_is_gc_const_v from_wordProg_env_101

/- HOL4: sptree_inter_v =
  Recclosure (merge_env from_wordProg_env_102 (merge_env reg_allocProg_env_149 init_env))
    [(«sptree_inter»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Con (SOME (Short «Ls»)) [Var (Short «v7»)])]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v8»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bn»)) [Pvar «v10»; Pvar «v9»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v15»)]; Var (Short «v10»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v15»)]; Var (Short «v13»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],Con (SOME (Short «Ls»)) [Var (Short «v23»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v24»)]; Var (Short «v18»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «sptree_mk_bs»);
                          App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v24»)]; Var (Short «v21»)]];
                       Var (Short «v23»)];
                    App Opapp [App Opapp [Var (Short «sptree_inter»); Var (Short «v22»)]; Var (Short «v19»)]])])]))]
    «sptree_inter» -/
def sptree_inter_v : v :=
  Recclosure (merge_env from_wordProg_env_102 (merge_env reg_allocProg_env_149 init_env))
    [(implode (lit "sptree_inter"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))])]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v8"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v13")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v16"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v23")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v18")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v21")))]],
                              Ident («namespace».Short (implode (lit "v23")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v19")))]])])]))]
    (implode (lit "sptree_inter"))

/- HOL4: from_wordProg_env_103 = write «sptree_inter» sptree_inter_v from_wordProg_env_102 -/
def from_wordProg_env_103 : sem_env v :=
  write (implode (lit "sptree_inter")) sptree_inter_v from_wordProg_env_102

/- HOL4: word_simp_all_names_v =
  Closure (merge_env from_wordProg_env_103 (merge_env reg_allocProg_env_149 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
         App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v2»)]; Var (Short «v1»)])]) -/
def word_simp_all_names_v : v :=
  Closure (merge_env from_wordProg_env_103 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "union_1"))), Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))])])

/- HOL4: from_wordProg_env_104 = write «word_simp_all_names» word_simp_all_names_v from_wordProg_env_103 -/
def from_wordProg_env_104 : sem_env v :=
  write (implode (lit "word_simp_all_names")) word_simp_all_names_v from_wordProg_env_103

/- HOL4: word_simp_get_var_imm_cs_v =
  Closure (merge_env from_wordProg_env_104 (merge_env reg_allocProg_env_149 init_env)) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
            App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v1»)]; Var (Short «v3»)]);
           (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v2»)])])) -/
def word_simp_get_var_imm_cs_v : v :=
  Closure (merge_env from_wordProg_env_104 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v3")))]),
          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_wordProg_env_105 = write «word_simp_get_var_imm_cs» word_simp_get_var_imm_cs_v from_wordProg_env_104 -/
def from_wordProg_env_105 : sem_env v :=
  write (implode (lit "word_simp_get_var_imm_cs")) word_simp_get_var_imm_cs_v from_wordProg_env_104

/- HOL4: word_simp_cmp_symmetric_v =
  Closure (merge_env from_wordProg_env_105 (merge_env reg_allocProg_env_149 init_env)) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Equal_1»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Lower»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Less_1»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Test»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Notequal»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Notlower»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Notless»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Nottest»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def word_simp_cmp_symmetric_v : v :=
  Closure (merge_env from_wordProg_env_105 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Test")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_wordProg_env_106 = write «word_simp_cmp_symmetric» word_simp_cmp_symmetric_v from_wordProg_env_105 -/
def from_wordProg_env_106 : sem_env v :=
  write (implode (lit "word_simp_cmp_symmetric")) word_simp_cmp_symmetric_v from_wordProg_env_105

/- HOL4: word_simp_const_fp_if_args_v =
  Closure (merge_env from_wordProg_env_106 (merge_env reg_allocProg_env_149 init_env)) «v5»
    (Fun «v7»
       (Fun «v8»
          (Fun «v6»
             (Mat (App Opapp [App Opapp [Var (Short «word_simp_get_var_imm_cs»); Var (Short «v8»)]; Var (Short «v6»)])
                [(Pcon (SOME (Short «None»)) [],
                  Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v7»)]; Var (Short «v6»)])
                    [(Pcon (SOME (Short «None»)) [],Con NONE [Var (Short «v7»); Var (Short «v8»)]);
                     (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                      Mat (Var (Short «v8»))
                        [(Pcon (SOME (Short «Reg_1»)) [Pvar «v1»],
                          If (App Opapp [Var (Short «word_simp_cmp_symmetric»); Var (Short «v5»)])
                            (Con NONE [Var (Short «v1»); Con (SOME (Short «Imm_1»)) [Var (Short «v3»)]])
                            (Con NONE [Var (Short «v7»); Var (Short «v8»)]));
                         (Pcon (SOME (Short «Imm_1»)) [Pvar «v2»],Con NONE [Var (Short «v7»); Var (Short «v8»)])])]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                  Con NONE [Var (Short «v7»); Con (SOME (Short «Imm_1»)) [Var (Short «v4»)]])])))) -/
def word_simp_const_fp_if_args_v : v :=
  Closure (merge_env from_wordProg_env_106 (merge_env reg_allocProg_env_149 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v6"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "word_simp_get_var_imm_cs"))),
                    Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v6")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v8")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v1"))],
                            ast.If
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "word_simp_cmp_symmetric"))),
                                  Ident («namespace».Short (implode (lit "v5")))])
                              (Con none
                                [Ident («namespace».Short (implode (lit "v1"))),
                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                    [Ident («namespace».Short (implode (lit "v3")))]])
                              (Con none
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v8")))])),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v2"))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v8")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                      [Ident («namespace».Short (implode (lit "v4")))]])]))))

/- HOL4: from_wordProg_env_107 = write «word_simp_const_fp_if_args» word_simp_const_fp_if_args_v from_wordProg_env_106 -/
def from_wordProg_env_107 : sem_env v :=
  write (implode (lit "word_simp_const_fp_if_args")) word_simp_const_fp_if_args_v from_wordProg_env_106

end from_wordProg
