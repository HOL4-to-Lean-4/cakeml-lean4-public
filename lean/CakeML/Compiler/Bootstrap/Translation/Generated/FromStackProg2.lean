import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg1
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

/- HOL4: stack_alloc_word_gen_gc_partial_move_code_v =
  Closure (merge_env from_stackProg_env_29 (merge_env from_labProg_env_280 init_env)) «v1»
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
                   [Con (SOME (Short «Get»)) [Lit (IntLit 6); Con (SOME (Short «Temp»)) [Lit (Word8 0w)]];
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
                            [Con (SOME (Short «Get»)) [Lit (IntLit 1); Con (SOME (Short «Temp»)) [Lit (Word8 8w)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «If»))
                                  [Con (SOME (Short «Lower»)) []; Lit (IntLit 0);
                                   Con (SOME (Short «Reg_1»)) [Lit (IntLit 6)]; Con (SOME (Short «Skip_1»)) [];
                                   Con (SOME (Short «Seq»))
                                     [Con (SOME (Short «Get»))
                                        [Lit (IntLit 6); Con (SOME (Short «Temp»)) [Lit (Word8 8w)]];
                                      Con (SOME (Short «If»))
                                        [Con (SOME (Short «Notlower»)) []; Lit (IntLit 0);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)]; Con (SOME (Short «Skip_1»)) [];
                                         App Opapp
                                           [Var (Short «stacklang_list_seq»);
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Get»))
                                                 [Lit (IntLit 1); Con (SOME (Short «Currheap»)) []];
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
                                                                         [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                          Lit (IntLit 1); Lit (IntLit 1);
                                                                          Con (SOME (Short «Imm_1»)) [Lit (IntLit 2)]]]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Short «Inst_1»))
                                                                      [Con (SOME (Short «Arith»))
                                                                         [Con (SOME (Short «Shift_1»))
                                                                            [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                                             Lit (IntLit 1); Lit (IntLit 1);
                                                                             Con (SOME (Short «Imm_1»))
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Short «data_to_word_shift_length»);
                                                                                   Var (Short «v2»)]]]]];
                                                                    Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [App Opapp
                                                                            [App Opapp
                                                                               [Var (Short «stack_alloc_clear_top_inst»);
                                                                                Var (Short «v1»)]; Lit (IntLit 5)];
                                                                          Let (SOME «k»)
                                                                            (App (Arith Sub IntT)
                                                                               [App Opapp
                                                                                  [Var
                                                                                     (Short
                                                                                        «data_to_word_small_shift_length»);
                                                                                   Var (Short «v2»)]; Lit (IntLit 1)])
                                                                            (If
                                                                               (App (Test (Compare Lt) IntT)
                                                                                  [Var (Short «k»); Lit (IntLit 0)])
                                                                               (Lit (IntLit 0)) (Var (Short «k»)))];
                                                                       Con (SOME (Short «::»))
                                                                         [Con (SOME (Short «Inst_1»))
                                                                            [Con (SOME (Short «Arith»))
                                                                               [Con (SOME (Short «Binop»))
                                                                                  [Con (SOME (Short «Or»)) [];
                                                                                   Lit (IntLit 5); Lit (IntLit 5);
                                                                                   Con (SOME (Short «Reg_1»))
                                                                                     [Lit (IntLit 1)]]]];
                                                                          Con (SOME (Short «[]»)) []]]]]];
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
                                                                         [Con (SOME (Short «Shift_1»))
                                                                            [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                             Lit (IntLit 1); Lit (IntLit 1);
                                                                             Con (SOME (Short «Imm_1»))
                                                                               [Let (SOME «k»)
                                                                                  (App (Arith Sub IntT)
                                                                                     [App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «asm_arch_width_bits»));
                                                                                         Var (Short «v1»)];
                                                                                      App Opapp
                                                                                        [Var
                                                                                           (Long «from_labProg»
                                                                                              (Short
                                                                                                 «data_to_word_recordtypeconfigseldeflen_size»));
                                                                                         Var (Short «v2»)]])
                                                                                  (If
                                                                                     (App (Test (Compare Lt) IntT)
                                                                                        [Var (Short «k»);
                                                                                         Lit (IntLit 0)])
                                                                                     (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Short «Inst_1»))
                                                                         [Con (SOME (Short «Arith»))
                                                                            [Con (SOME (Short «Binop»))
                                                                               [Con (SOME (Short «Add»)) [];
                                                                                Lit (IntLit 1); Lit (IntLit 1);
                                                                                Con (SOME (Short «Imm_1»))
                                                                                  [Lit (IntLit 1)]]]];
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
                                                                                     [Var
                                                                                        (Short «stack_alloc_memcpy_code»);
                                                                                      Var (Short «v1»)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Con (SOME (Short «Inst_1»))
                                                                                        [Con (SOME (Short «Arith»))
                                                                                           [Con (SOME (Short «Binop»))
                                                                                              [Con (SOME (Short «Or»))
                                                                                                 []; Lit (IntLit 0);
                                                                                               Lit (IntLit 6);
                                                                                               Con
                                                                                                 (SOME (Short «Reg_1»))
                                                                                                 [Lit (IntLit 6)]]]];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Con (SOME (Short «Inst_1»))
                                                                                           [Con (SOME (Short «Arith»))
                                                                                              [Con
                                                                                                 (SOME (Short «Shift_1»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Long «Ast»
                                                                                                          (Short «Lsl»)))
                                                                                                    []; Lit (IntLit 0);
                                                                                                  Lit (IntLit 0);
                                                                                                  Con
                                                                                                    (SOME
                                                                                                       (Short «Imm_1»))
                                                                                                    [App Opapp
                                                                                                       [Var
                                                                                                          (Long
                                                                                                             «from_labProg»
                                                                                                             (Short
                                                                                                                «asm_arch_shift»));
                                                                                                        Var (Short «v1»)]]]]];
                                                                                         Con (SOME (Short «::»))
                                                                                           [Con (SOME (Short «Inst_1»))
                                                                                              [Con
                                                                                                 (SOME (Short «Arith»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Binop»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Sub»))
                                                                                                       [];
                                                                                                     Lit (IntLit 2);
                                                                                                     Lit (IntLit 2);
                                                                                                     Con
                                                                                                       (SOME
                                                                                                          (Short «Reg_1»))
                                                                                                       [Lit (IntLit 0)]]]];
                                                                                            Con (SOME (Short «::»))
                                                                                              [Con
                                                                                                 (SOME (Short «Inst_1»))
                                                                                                 [Con
                                                                                                    (SOME
                                                                                                       (Short «Arith»))
                                                                                                    [Con
                                                                                                       (SOME
                                                                                                          (Short «Binop»))
                                                                                                       [Con
                                                                                                          (SOME
                                                                                                             (Short «Or»))
                                                                                                          [];
                                                                                                        Lit (IntLit 0);
                                                                                                        Lit (IntLit 4);
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short
                                                                                                                «Reg_1»))
                                                                                                          [Lit
                                                                                                             (IntLit 4)]]]];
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
                                                                                                                «Shift_1»))
                                                                                                          [Con
                                                                                                             (SOME
                                                                                                                (Long
                                                                                                                   «Ast»
                                                                                                                   (Short
                                                                                                                      «Lsl»)))
                                                                                                             [];
                                                                                                           Lit
                                                                                                             (IntLit 0);
                                                                                                           Lit
                                                                                                             (IntLit 0);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Imm_1»))
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   2)]]]];
                                                                                                  Con
                                                                                                    (SOME (Short «::»))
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
                                                                                                             (IntLit 0);
                                                                                                           Con
                                                                                                             (SOME
                                                                                                                (Short
                                                                                                                   «Addr»))
                                                                                                             [Lit
                                                                                                                (IntLit
                                                                                                                   2);
                                                                                                              Lit
                                                                                                                (IntLit
                                                                                                                   0)]]];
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
                                                                                                                      1);
                                                                                                                 Lit
                                                                                                                   (IntLit
                                                                                                                      4);
                                                                                                                 Con
                                                                                                                   (SOME
                                                                                                                      (Short
                                                                                                                         «Reg_1»))
                                                                                                                   [Lit
                                                                                                                      (IntLit
                                                                                                                         4)]]]];
                                                                                                        Con
                                                                                                          (SOME
                                                                                                             (Short «::»))
                                                                                                          [App Opapp
                                                                                                             [App Opapp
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
                                                                                                                      []]]]]]]]]]]]]]]]]]]]];
                                                        Con (SOME (Short «[]»)) []]]]]]]]]; Con (SOME (Short «[]»)) []]]]]]]]])) -/
def stack_alloc_word_gen_gc_partial_move_code_v : v :=
  Closure (merge_env from_stackProg_env_29 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                        [Lit (IntLit (int_of_num 6)),
                          Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 0))]],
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
                                [Con (some («namespace».Short (implode (lit "Get"))))
                                    [Lit (IntLit (int_of_num 1)),
                                      Con (some («namespace».Short (implode (lit "Temp")))) [Lit (Word8 (n2w 8))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "If"))))
                                        [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                          Lit (IntLit (int_of_num 0)),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Lit (IntLit (int_of_num 6))],
                                          Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                          Con (some («namespace».Short (implode (lit "Seq"))))
                                            [Con (some («namespace».Short (implode (lit "Get"))))
                                                [Lit (IntLit (int_of_num 6)),
                                                  Con (some («namespace».Short (implode (lit "Temp"))))
                                                    [Lit (Word8 (n2w 8))]],
                                              Con (some («namespace».Short (implode (lit "If"))))
                                                [Con (some («namespace».Short (implode (lit "Notlower")))) [],
                                                  Lit (IntLit (int_of_num 0)),
                                                  Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                    [Lit (IntLit (int_of_num 1))],
                                                  Con (some («namespace».Short (implode (lit "Skip_1")))) [],
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con (some («namespace».Short (implode (lit "Get"))))
                                                            [Lit (IntLit (int_of_num 1)),
                                                              Con (some («namespace».Short (implode (lit "Currheap"))))
                                                                []],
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
                                                                          Lit (IntLit (int_of_num 0)),
                                                                          Lit (IntLit (int_of_num 0)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Reg_1"))))
                                                                            [Lit (IntLit (int_of_num 1))]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Mem"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Load"))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Addr"))))
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Lit (IntLit (int_of_num 0))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con (some («namespace».Short (implode (lit "If"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Test"))))
                                                                            [],
                                                                          Lit (IntLit (int_of_num 1)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "Imm_1"))))
                                                                            [Lit (IntLit (int_of_num 3))],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "stacklang_list_seq"))),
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
                                                                                                        (lit "Lsr")))))
                                                                                                [],
                                                                                              Lit
                                                                                                (IntLit (int_of_num 1)),
                                                                                              Lit
                                                                                                (IntLit (int_of_num 1)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Imm_1"))))
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num
                                                                                                        2))]]]],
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
                                                                                                      (lit "Shift_1"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Lsl")))))
                                                                                                    [],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1)),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Imm_1"))))
                                                                                                    [App Opapp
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
                                                                                            (implode (lit "::"))))
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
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
                                                                                                      (int_of_num 5))],
                                                                                              Let
                                                                                                (some
                                                                                                  (implode (lit "k")))
                                                                                                (App
                                                                                                  (Arith ast.Sub IntT)
                                                                                                  [App Opapp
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
                                                                                                    (Test (Compare Lt)
                                                                                                      IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "k"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0))])
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "k")))))],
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
                                                                                                      (lit "[]"))))
                                                                                                []]]]]],
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "stacklang_list_seq"))),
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
                                                                                                  (lit "Binop"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Or"))))
                                                                                                [],
                                                                                              Lit
                                                                                                (IntLit (int_of_num 6)),
                                                                                              Lit
                                                                                                (IntLit (int_of_num 1)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Reg_1"))))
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
                                                                                                      (lit "Shift_1"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit "Ast"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Lsr")))))
                                                                                                    [],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1)),
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 1)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "Imm_1"))))
                                                                                                    [Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit "k")))
                                                                                                        (App
                                                                                                          (Arith ast.Sub
                                                                                                            IntT)
                                                                                                          [App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "asm_arch_width_bits")))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v1")))],
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_labProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "data_to_word_recordtypeconfigseldeflen_size")))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v2")))]])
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
                                                                                                                  "k")))))]]]],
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
                                                                                                                "Add"))))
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
                                                                                                                                                        []]]]]]]]]]]]]]]]]]]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))

/- HOL4: from_stackProg_env_30 =
  write «stack_alloc_word_gen_gc_partial_move_code» stack_alloc_word_gen_gc_partial_move_code_v from_stackProg_env_29 -/
def from_stackProg_env_30 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_code")) stack_alloc_word_gen_gc_partial_move_code_v
    from_stackProg_env_29

/- HOL4: stack_alloc_word_gen_gc_partial_move_bitmap_code_v =
  Closure (merge_env from_stackProg_env_30 (merge_env from_labProg_env_280 init_env)) «v1»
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
                               [App Opapp [Var (Short «stack_alloc_word_gen_gc_partial_move_code»); Var (Short «v1»)];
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
def stack_alloc_word_gen_gc_partial_move_bitmap_code_v : v :=
  Closure (merge_env from_stackProg_env_30 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                                        [Ident
                                            («namespace».Short
                                              (implode (lit "stack_alloc_word_gen_gc_partial_move_code"))),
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

/- HOL4: from_stackProg_env_31 =
  write «stack_alloc_word_gen_gc_partial_move_bitmap_code» stack_alloc_word_gen_gc_partial_move_bitmap_code_v
    from_stackProg_env_30 -/
def from_stackProg_env_31 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_bitmap_code"))
    stack_alloc_word_gen_gc_partial_move_bitmap_code_v from_stackProg_env_30

/- HOL4: stack_alloc_word_gen_gc_partial_move_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_31 (merge_env from_labProg_env_280 init_env)) «v1»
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
                         [App Opapp [Var (Short «stack_alloc_word_gen_gc_partial_move_bitmap_code»); Var (Short «v1»)];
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
def stack_alloc_word_gen_gc_partial_move_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_31 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                                [Ident
                                    («namespace».Short
                                      (implode (lit "stack_alloc_word_gen_gc_partial_move_bitmap_code"))),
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

/- HOL4: from_stackProg_env_32 =
  write «stack_alloc_word_gen_gc_partial_move_bitmaps_code» stack_alloc_word_gen_gc_partial_move_bitmaps_code_v
    from_stackProg_env_31 -/
def from_stackProg_env_32 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_bitmaps_code"))
    stack_alloc_word_gen_gc_partial_move_bitmaps_code_v from_stackProg_env_31

/- HOL4: stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v =
  Closure (merge_env from_stackProg_env_32 (merge_env from_labProg_env_280 init_env)) «v1»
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
                               [App Opapp
                                  [Var (Short «stack_alloc_word_gen_gc_partial_move_bitmaps_code»); Var (Short «v1»)];
                                Var (Short «v2»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Stackloadany»)) [Lit (IntLit 9); Lit (IntLit 8)];
                                Con (SOME (Short «[]»)) []]]]]]]; Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v : v :=
  Closure (merge_env from_stackProg_env_32 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                                              (implode (lit "stack_alloc_word_gen_gc_partial_move_bitmaps_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Stackloadany"))))
                                        [Lit (IntLit (int_of_num 9)), Lit (IntLit (int_of_num 8))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_33 =
  write «stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code»
    stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v from_stackProg_env_32 -/
def from_stackProg_env_33 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code"))
    stack_alloc_word_gen_gc_partial_move_roots_bitmaps_code_v from_stackProg_env_32

/- HOL4: stack_alloc_word_gen_gc_partial_move_list_code_v =
  Closure (merge_env from_stackProg_env_33 (merge_env from_labProg_env_280 init_env)) «v1»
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
                            [App Opapp [Var (Short «stack_alloc_word_gen_gc_partial_move_code»); Var (Short «v1»)];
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
def stack_alloc_word_gen_gc_partial_move_list_code_v : v :=
  Closure (merge_env from_stackProg_env_33 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                                    [Ident
                                        («namespace».Short (implode (lit "stack_alloc_word_gen_gc_partial_move_code"))),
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

/- HOL4: from_stackProg_env_34 =
  write «stack_alloc_word_gen_gc_partial_move_list_code» stack_alloc_word_gen_gc_partial_move_list_code_v
    from_stackProg_env_33 -/
def from_stackProg_env_34 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_list_code"))
    stack_alloc_word_gen_gc_partial_move_list_code_v from_stackProg_env_33

/- HOL4: stack_alloc_word_gen_gc_partial_move_ref_list_code_v =
  Closure (merge_env from_stackProg_env_34 (merge_env from_labProg_env_280 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Short «Loop»))
          [Con (SOME (Short «If»))
             [Con (SOME (Short «Notequal»)) []; Lit (IntLit 9); Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)];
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
                               [App Opapp
                                  [Var (Short «stack_alloc_word_gen_gc_partial_move_list_code»); Var (Short «v1»)];
                                Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]]];
              Con (SOME (Short «Break»)) [Lit (IntLit 0)]]])) -/
def stack_alloc_word_gen_gc_partial_move_ref_list_code_v : v :=
  Closure (merge_env from_stackProg_env_34 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Short (implode (lit "Loop"))))
        [Con (some («namespace».Short (implode (lit "If"))))
            [Con (some («namespace».Short (implode (lit "Notequal")))) [], Lit (IntLit (int_of_num 9)),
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
                                              (implode (lit "stack_alloc_word_gen_gc_partial_move_list_code"))),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
              Con (some («namespace».Short (implode (lit "Break")))) [Lit (IntLit (int_of_num 0))]]]))

/- HOL4: from_stackProg_env_35 =
  write «stack_alloc_word_gen_gc_partial_move_ref_list_code» stack_alloc_word_gen_gc_partial_move_ref_list_code_v
    from_stackProg_env_34 -/
def from_stackProg_env_35 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_ref_list_code"))
    stack_alloc_word_gen_gc_partial_move_ref_list_code_v from_stackProg_env_34

/- HOL4: stack_alloc_word_gen_gc_partial_move_data_code_v =
  Closure (merge_env from_stackProg_env_35 (merge_env from_labProg_env_280 init_env)) «v1»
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
                                           [Var (Short «stack_alloc_word_gen_gc_partial_move_list_code»);
                                            Var (Short «v1»)]; Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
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
def stack_alloc_word_gen_gc_partial_move_data_code_v : v :=
  Closure (merge_env from_stackProg_env_35 (merge_env from_labProg_env_280 init_env)) (implode (lit "v1"))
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
                                                          (implode
                                                            (lit "stack_alloc_word_gen_gc_partial_move_list_code"))),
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

/- HOL4: from_stackProg_env_36 =
  write «stack_alloc_word_gen_gc_partial_move_data_code» stack_alloc_word_gen_gc_partial_move_data_code_v
    from_stackProg_env_35 -/
def from_stackProg_env_36 : sem_env v :=
  write (implode (lit "stack_alloc_word_gen_gc_partial_move_data_code"))
    stack_alloc_word_gen_gc_partial_move_data_code_v from_stackProg_env_35

/- HOL4: stack_alloc_word_gc_partial_or_full_v =
  Closure (merge_env from_stackProg_env_36 (merge_env from_labProg_env_280 init_env)) «v4»
    (Fun «v5»
       (Fun «v3»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «[]»)) [],
               App Opapp
                 [Var (Short «stacklang_list_seq»);
                  App ListAppend
                    [Con (SOME (Short «::»))
                       [Con (SOME (Short «Get»)) [Lit (IntLit 8); Con (SOME (Short «Triggergc»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Get»)) [Lit (IntLit 7); Con (SOME (Short «Endofheap»)) []];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «Inst_1»))
                                [Con (SOME (Short «Arith»))
                                   [Con (SOME (Short «Binop»))
                                      [Con (SOME (Short «Sub»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                       Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)]]]]; Con (SOME (Short «[]»)) []]]];
                     Var (Short «v3»)]]);
              (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
               App Opapp
                 [Var (Short «stacklang_list_seq»);
                  Con (SOME (Short «::»))
                    [Con (SOME (Short «Get»)) [Lit (IntLit 8); Con (SOME (Short «Triggergc»)) []];
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Get»)) [Lit (IntLit 7); Con (SOME (Short «Endofheap»)) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Short «Inst_1»))
                             [Con (SOME (Short «Arith»))
                                [Con (SOME (Short «Binop»))
                                   [Con (SOME (Short «Sub»)) []; Lit (IntLit 7); Lit (IntLit 7);
                                    Con (SOME (Short «Reg_1»)) [Lit (IntLit 8)]]]];
                           Con (SOME (Short «::»))
                             [Con (SOME (Short «If»))
                                [Con (SOME (Short «Notlower»)) []; Lit (IntLit 7);
                                 Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                 App Opapp [Var (Short «stacklang_list_seq»); Var (Short «v5»)];
                                 App Opapp [Var (Short «stacklang_list_seq»); Var (Short «v3»)]];
                              Con (SOME (Short «[]»)) []]]]]])]))) -/
def stack_alloc_word_gc_partial_or_full_v : v :=
  Closure (merge_env from_stackProg_env_36 (merge_env from_labProg_env_280 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  App ListAppend
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Get"))))
                            [Lit (IntLit (int_of_num 8)),
                              Con (some («namespace».Short (implode (lit "Triggergc")))) []],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Get"))))
                                [Lit (IntLit (int_of_num 7)),
                                  Con (some («namespace».Short (implode (lit "Endofheap")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                              Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                              Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                [Lit (IntLit (int_of_num 8))]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Get"))))
                        [Lit (IntLit (int_of_num 8)), Con (some («namespace».Short (implode (lit "Triggergc")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Get"))))
                            [Lit (IntLit (int_of_num 7)),
                              Con (some («namespace».Short (implode (lit "Endofheap")))) []],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Inst_1"))))
                                [Con (some («namespace».Short (implode (lit "Arith"))))
                                    [Con (some («namespace».Short (implode (lit "Binop"))))
                                        [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                          Lit (IntLit (int_of_num 7)), Lit (IntLit (int_of_num 7)),
                                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                                            [Lit (IntLit (int_of_num 8))]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "If"))))
                                    [Con (some («namespace».Short (implode (lit "Notlower")))) [],
                                      Lit (IntLit (int_of_num 7)),
                                      Con (some («namespace».Short (implode (lit "Reg_1"))))
                                        [Lit (IntLit (int_of_num 1))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "stacklang_list_seq"))),
                                          Ident («namespace».Short (implode (lit "v3")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])))

/- HOL4: from_stackProg_env_37 =
  write «stack_alloc_word_gc_partial_or_full» stack_alloc_word_gc_partial_or_full_v from_stackProg_env_36 -/
def from_stackProg_env_37 : sem_env v :=
  write (implode (lit "stack_alloc_word_gc_partial_or_full")) stack_alloc_word_gc_partial_or_full_v
    from_stackProg_env_36

end from_stackProg
