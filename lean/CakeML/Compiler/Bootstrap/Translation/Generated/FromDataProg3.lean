import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg2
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

/- HOL4: data_to_word_assign_copyword_v =
  Closure (merge_env from_dataProg_env_87 (merge_env from_wordProg_env_403 init_env)) «v16»
    (Fun «v20»
       (Fun «v18»
          (Fun «v17»
             (Fun «v19»
                (Fun «v15»
                   (Mat (Var (Short «v15»))
                      [(Pcon (SOME (Short «[]»)) [],
                        Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v18»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                        Mat (Var (Short «v13»))
                          [(Pcon (SOME (Short «[]»)) [],
                            Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v18»)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                            Mat (Var (Short «v11»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Con NONE [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v18»)]);
                               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                                Mat (Var (Short «v9»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Mat
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v16»)];
                                             Lit (IntLit 0)]; Lit (IntLit 0)])
                                      [(Pcon (SOME (Short «None»)) [],
                                        Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v18»)]);
                                       (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                        Let (SOME «v1»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «min»);
                                                 App Opapp
                                                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                    App Opapp
                                                      [Var
                                                         (Long «from_labProg»
                                                            (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                       Var (Short «v16»)]]];
                                              App (Arith (Div RoundDown) IntT)
                                                [App Opapp
                                                   [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                                    App Opapp
                                                      [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                       App Opapp
                                                         [Var
                                                            (Long «from_labProg»
                                                               (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                          Var (Short «v16»)]]]; Lit (IntLit 16)]])
                                          (Con NONE
                                             [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                [Con (SOME (Short «Equal_1»)) [];
                                                 App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)];
                                                 Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                 Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v17»)];
                                                    Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                                 App Opapp
                                                   [Var (Short «data_to_word_list_seq»);
                                                    Con (SOME (Short «::»))
                                                      [App Opapp
                                                         [Var (Short «data_to_word_bignumhalt»);
                                                          App Opapp
                                                            [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                            [Lit (IntLit 1);
                                                             Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                               [App Opapp
                                                                  [Var (Short «data_to_word_adjust_var»);
                                                                   Var (Short «v10»)]]];
                                                          Con (SOME (Short «::»))
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «data_to_word_allocvar»);
                                                                      Var (Short «v16»)]; Var (Short «v1»)];
                                                                App Opapp
                                                                  [App Opapp
                                                                     [Var
                                                                        (Long «from_wordProg»
                                                                           (Short «sptree_list_insert»));
                                                                      Var (Short «v15»)];
                                                                   App Opapp
                                                                     [Var (Short «data_to_word_get_names»);
                                                                      Var (Short «v19»)]]];
                                                             Con (SOME (Short «::»))
                                                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                  [Lit (IntLit 1);
                                                                   Con (SOME (Long «from_wordProg» (Short «Lookup»)))
                                                                     [Con
                                                                        (SOME (Long «from_stackProg» (Short «Nextfree»)))
                                                                        []]];
                                                                Con (SOME (Short «::»))
                                                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                     [Lit (IntLit 5);
                                                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                        [Con (SOME (Short «Or»)) [];
                                                                         Con (SOME (Short «::»))
                                                                           [Con
                                                                              (SOME
                                                                                 (Long «from_wordProg» (Short «Const_2»)))
                                                                              [Var (Short «v2»)];
                                                                            Con (SOME (Short «::»))
                                                                              [Con
                                                                                 (SOME
                                                                                    (Long «from_wordProg»
                                                                                       (Short «Shift_2»)))
                                                                                 [Con (SOME (Long «Ast» (Short «Lsl»)))
                                                                                    [];
                                                                                  Con
                                                                                    (SOME
                                                                                       (Long «from_wordProg»
                                                                                          (Short «Var_1»)))
                                                                                    [App Opapp
                                                                                       [Var
                                                                                          (Short
                                                                                             «data_to_word_adjust_var»);
                                                                                        Var (Short «v10»)]];
                                                                                  Con
                                                                                    (SOME
                                                                                       (Long «from_wordProg»
                                                                                          (Short «Const_2»)))
                                                                                    [Let (SOME «k»)
                                                                                       (App (Arith Sub IntT)
                                                                                          [Let (SOME «k»)
                                                                                             (App (Arith Sub IntT)
                                                                                                [App Opapp
                                                                                                   [Var
                                                                                                      (Long
                                                                                                         «from_labProg»
                                                                                                         (Short
                                                                                                            «asm_arch_width_bits»));
                                                                                                    App Opapp
                                                                                                      [Var
                                                                                                         (Long
                                                                                                            «from_labProg»
                                                                                                            (Short
                                                                                                               «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                       Var (Short «v16»)]];
                                                                                                 App Opapp
                                                                                                   [Var
                                                                                                      (Long
                                                                                                         «from_labProg»
                                                                                                         (Short
                                                                                                            «data_to_word_recordtypeconfigseldeflen_size»));
                                                                                                    Var (Short «v16»)]])
                                                                                             (If
                                                                                                (App
                                                                                                   (Test (Compare Lt)
                                                                                                      IntT)
                                                                                                   [Var (Short «k»);
                                                                                                    Lit (IntLit 0)])
                                                                                                (Lit (IntLit 0))
                                                                                                (Var (Short «k»)));
                                                                                           Lit (IntLit 1)])
                                                                                       (If
                                                                                          (App (Test (Compare Lt) IntT)
                                                                                             [Var (Short «k»);
                                                                                              Lit (IntLit 0)])
                                                                                          (Lit (IntLit 0))
                                                                                          (Var (Short «k»)))]];
                                                                               Con (SOME (Short «[]»)) []]]]];
                                                                   Con (SOME (Short «::»))
                                                                     [Con
                                                                        (SOME (Long «from_wordProg» (Short «Store_1»)))
                                                                        [Con
                                                                           (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                           [Lit (IntLit 1)]; Lit (IntLit 5)];
                                                                      Con (SOME (Short «::»))
                                                                        [Con
                                                                           (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                           [Lit (IntLit 7);
                                                                            Con
                                                                              (SOME
                                                                                 (Long «from_wordProg» (Short «Shift_2»)))
                                                                              [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                                               Con
                                                                                 (SOME
                                                                                    (Long «from_wordProg»
                                                                                       (Short «Var_1»)))
                                                                                 [App Opapp
                                                                                    [Var
                                                                                       (Short «data_to_word_adjust_var»);
                                                                                     Var (Short «v10»)]];
                                                                               Con
                                                                                 (SOME
                                                                                    (Long «from_wordProg»
                                                                                       (Short «Const_2»)))
                                                                                 [Lit (IntLit 1)]]];
                                                                         Con (SOME (Short «::»))
                                                                           [Con
                                                                              (SOME
                                                                                 (Long «from_wordProg» (Short «Assign»)))
                                                                              [Lit (IntLit 9);
                                                                               Con
                                                                                 (SOME
                                                                                    (Long «from_wordProg»
                                                                                       (Short «Const_2»)))
                                                                                 [Lit (IntLit 0)]];
                                                                            Con (SOME (Short «::»))
                                                                              [App Opapp
                                                                                 [App Opapp
                                                                                    [App Opapp
                                                                                       [App Opapp
                                                                                          [Var
                                                                                             (Short
                                                                                                «data_to_word_make_ptr_bits_code»);
                                                                                           Var (Short «v16»)];
                                                                                        Lit (IntLit 9)]; Lit (IntLit 7)];
                                                                                  Lit (IntLit 3)];
                                                                               Con (SOME (Short «::»))
                                                                                 [Con
                                                                                    (SOME
                                                                                       (Long «from_wordProg»
                                                                                          (Short «Assign»)))
                                                                                    [Lit (IntLit 13);
                                                                                     Con
                                                                                       (SOME
                                                                                          (Long «from_wordProg»
                                                                                             (Short «Op»)))
                                                                                       [Con (SOME (Short «Add»)) [];
                                                                                        Con (SOME (Short «::»))
                                                                                          [Con
                                                                                             (SOME
                                                                                                (Long «from_wordProg»
                                                                                                   (Short «Var_1»)))
                                                                                             [Lit (IntLit 1)];
                                                                                           Con (SOME (Short «::»))
                                                                                             [Con
                                                                                                (SOME
                                                                                                   (Long «from_wordProg»
                                                                                                      (Short «Const_2»)))
                                                                                                [App Opapp
                                                                                                   [Var
                                                                                                      (Long
                                                                                                         «from_labProg»
                                                                                                         (Short
                                                                                                            «asm_arch_bytes»));
                                                                                                    App Opapp
                                                                                                      [Var
                                                                                                         (Long
                                                                                                            «from_labProg»
                                                                                                            (Short
                                                                                                               «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                       Var (Short «v16»)]]];
                                                                                              Con (SOME (Short «[]»)) []]]]];
                                                                                  Con (SOME (Short «::»))
                                                                                    [Con
                                                                                       (SOME
                                                                                          (Long «from_wordProg»
                                                                                             (Short «Set_1»)))
                                                                                       [Con
                                                                                          (SOME
                                                                                             (Long «from_stackProg»
                                                                                                (Short «Nextfree»))) [];
                                                                                        Con
                                                                                          (SOME
                                                                                             (Long «from_wordProg»
                                                                                                (Short «Op»)))
                                                                                          [Con (SOME (Short «Add»)) [];
                                                                                           Con (SOME (Short «::»))
                                                                                             [Con
                                                                                                (SOME
                                                                                                   (Long «from_wordProg»
                                                                                                      (Short «Var_1»)))
                                                                                                [Lit (IntLit 13)];
                                                                                              Con (SOME (Short «::»))
                                                                                                [Con
                                                                                                   (SOME
                                                                                                      (Long
                                                                                                         «from_wordProg»
                                                                                                         (Short
                                                                                                            «Shift_2»)))
                                                                                                   [Con
                                                                                                      (SOME
                                                                                                         (Long «Ast»
                                                                                                            (Short «Lsl»)))
                                                                                                      [];
                                                                                                    Con
                                                                                                      (SOME
                                                                                                         (Long
                                                                                                            «from_wordProg»
                                                                                                            (Short
                                                                                                               «Var_1»)))
                                                                                                      [Lit (IntLit 7)];
                                                                                                    Con
                                                                                                      (SOME
                                                                                                         (Long
                                                                                                            «from_wordProg»
                                                                                                            (Short
                                                                                                               «Const_2»)))
                                                                                                      [App Opapp
                                                                                                         [Var
                                                                                                            (Long
                                                                                                               «from_labProg»
                                                                                                               (Short
                                                                                                                  «asm_arch_shift»));
                                                                                                          App Opapp
                                                                                                            [Var
                                                                                                               (Long
                                                                                                                  «from_labProg»
                                                                                                                  (Short
                                                                                                                     «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v16»)]]]];
                                                                                                 Con (SOME (Short «[]»))
                                                                                                   []]]]];
                                                                                     Con (SOME (Short «::»))
                                                                                       [Con
                                                                                          (SOME
                                                                                             (Long «from_wordProg»
                                                                                                (Short «Assign»)))
                                                                                          [Lit (IntLit 11);
                                                                                           Con
                                                                                             (SOME
                                                                                                (Long «from_wordProg»
                                                                                                   (Short «Op»)))
                                                                                             [Con (SOME (Short «Add»))
                                                                                                [];
                                                                                              Con (SOME (Short «::»))
                                                                                                [App Opapp
                                                                                                   [App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «data_to_word_real_addr»);
                                                                                                       Var (Short «v16»)];
                                                                                                    App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «data_to_word_adjust_var»);
                                                                                                       Var (Short «v14»)]];
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [App Opapp
                                                                                                      [App Opapp
                                                                                                         [Var
                                                                                                            (Short
                                                                                                               «data_to_word_real_offset»);
                                                                                                          Var
                                                                                                            (Short «v16»)];
                                                                                                       App Opapp
                                                                                                         [Var
                                                                                                            (Short
                                                                                                               «data_to_word_adjust_var»);
                                                                                                          Var
                                                                                                            (Short «v12»)]];
                                                                                                    Con
                                                                                                      (SOME (Short «[]»))
                                                                                                      []]]]];
                                                                                        Con (SOME (Short «::»))
                                                                                          [Con
                                                                                             (SOME
                                                                                                (Long «from_wordProg»
                                                                                                   (Short
                                                                                                      «Mustterminate»)))
                                                                                             [Con
                                                                                                (SOME
                                                                                                   (Long «from_wordProg»
                                                                                                      (Short «Call_1»)))
                                                                                                [Con
                                                                                                   (SOME (Short «Some»))
                                                                                                   [Con NONE
                                                                                                      [Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «data_to_word_adjust_var»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «v17»)];
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «[]»))
                                                                                                            []];
                                                                                                       Con NONE
                                                                                                         [App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «data_to_word_adjust_sets»);
                                                                                                             App Opapp
                                                                                                               [Var
                                                                                                                  (Short
                                                                                                                     «data_to_word_get_names»);
                                                                                                                Var
                                                                                                                  (Short
                                                                                                                     «v19»)]];
                                                                                                          Con NONE
                                                                                                            [Con
                                                                                                               (SOME
                                                                                                                  (Long
                                                                                                                     «from_wordProg»
                                                                                                                     (Short
                                                                                                                        «Skip_1»)))
                                                                                                               [];
                                                                                                             Con NONE
                                                                                                               [Var
                                                                                                                  (Short
                                                                                                                     «v20»);
                                                                                                                Var
                                                                                                                  (Short
                                                                                                                     «v18»)]]]]];
                                                                                                 Con
                                                                                                   (SOME (Short «Some»))
                                                                                                   [Lit (IntLit 41)];
                                                                                                 Con (SOME (Short «::»))
                                                                                                   [App Opapp
                                                                                                      [Var
                                                                                                         (Short
                                                                                                            «data_to_word_adjust_var»);
                                                                                                       Var (Short «v10»)];
                                                                                                    Con
                                                                                                      (SOME (Short «::»))
                                                                                                      [Lit (IntLit 11);
                                                                                                       Con
                                                                                                         (SOME
                                                                                                            (Short «::»))
                                                                                                         [Lit
                                                                                                            (IntLit 13);
                                                                                                          Con
                                                                                                            (SOME
                                                                                                               (Short
                                                                                                                  «::»))
                                                                                                            [Lit
                                                                                                               (IntLit 3);
                                                                                                             Con
                                                                                                               (SOME
                                                                                                                  (Short
                                                                                                                     «[]»))
                                                                                                               []]]]];
                                                                                                 Con
                                                                                                   (SOME (Short «None»))
                                                                                                   []]];
                                                                                           Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]];
                                              App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]))]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                                    Mat (Var (Short «v7»))
                                      [(Pcon (SOME (Short «[]»)) [],
                                        Con NONE
                                          [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v18»)]);
                                       (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                                        Mat (Var (Short «v5»))
                                          [(Pcon (SOME (Short «[]»)) [],
                                            Con NONE
                                              [App Opapp
                                                 [Var (Short «data_to_word_list_seq»);
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                          [Con (SOME (Short «Add»)) [];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_real_addr»);
                                                                    Var (Short «v16»)];
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_adjust_var»);
                                                                    Var (Short «v14»)]];
                                                              Con (SOME (Short «::»))
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «data_to_word_real_offset»);
                                                                       Var (Short «v16»)];
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v12»)]]; Con (SOME (Short «[]»)) []]]]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                          [Lit (IntLit 3);
                                                           Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                             [Con (SOME (Short «Add»)) [];
                                                              Con (SOME (Short «::»))
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «data_to_word_real_addr»);
                                                                       Var (Short «v16»)];
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v8»)]];
                                                                 Con (SOME (Short «::»))
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_real_offset»);
                                                                          Var (Short «v16»)];
                                                                       App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v6»)]];
                                                                    Con (SOME (Short «[]»)) []]]]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                             [Lit (IntLit 5); Var (Short «data_to_word_unit»)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                                [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                                   [Con (SOME (Short «Some»))
                                                                      [Con NONE
                                                                         [Con (SOME (Short «::»))
                                                                            [App Opapp
                                                                               [Var (Short «data_to_word_adjust_var»);
                                                                                Var (Short «v17»)];
                                                                             Con (SOME (Short «[]»)) []];
                                                                          Con NONE
                                                                            [App Opapp
                                                                               [Var (Short «data_to_word_adjust_sets»);
                                                                                App Opapp
                                                                                  [Var (Short «data_to_word_get_names»);
                                                                                   Var (Short «v19»)]];
                                                                             Con NONE
                                                                               [Con
                                                                                  (SOME
                                                                                     (Long «from_wordProg»
                                                                                        (Short «Skip_1»))) [];
                                                                                Con NONE
                                                                                  [Var (Short «v20»); Var (Short «v18»)]]]]];
                                                                    Con (SOME (Short «Some»)) [Lit (IntLit 41)];
                                                                    Con (SOME (Short «::»))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v10»)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (IntLit 1);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (IntLit 3);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (IntLit 5);
                                                                                Con (SOME (Short «[]»)) []]]]];
                                                                    Con (SOME (Short «None»)) []]];
                                                              Con (SOME (Short «[]»)) []]]]]];
                                               App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]);
                                           (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                                            Con NONE
                                              [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []; Var (Short «v18»)])])])])])])])))))) -/
def data_to_word_assign_copyword_v : v :=
  Closure (merge_env from_dataProg_env_87 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v20"))
      (Fun (implode (lit "v18"))
        (Fun (implode (lit "v17"))
          (Fun (implode (lit "v19"))
            (Fun (implode (lit "v15"))
              (Mat (Ident («namespace».Short (implode (lit "v15"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Skip_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v18")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Skip_1")))))
                                [],
                              Ident («namespace».Short (implode (lit "v18")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Mat (Ident («namespace».Short (implode (lit "v11"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Skip_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v18")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                Mat (Ident («namespace».Short (implode (lit "v9"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                                    Ident («namespace».Short (implode (lit "v16")))],
                                                Lit (IntLit (int_of_num 0))],
                                            Lit (IntLit (int_of_num 0))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                                                Ident («namespace».Short (implode (lit "v18")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v2"))],
                                            Let (some (implode (lit "v1")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "min"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "exp"))),
                                                              Lit (IntLit (int_of_num 2))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldeflen_size")))),
                                                              Ident («namespace».Short (implode (lit "v16")))]]],
                                                  App (Arith (ast.Div RoundDown) IntT)
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "exp"))),
                                                              Lit (IntLit (int_of_num 2))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "asm_arch_width_bits")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                  Ident («namespace».Short (implode (lit "v16")))]]],
                                                      Lit (IntLit (int_of_num 16))]])
                                              (Con none
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                        [Lit (IntLit (int_of_num 0))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Assign")))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v17")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Lit (IntLit (int_of_num 0))]],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_bignumhalt"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v10")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [Lit (IntLit (int_of_num 1)),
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
                                                                                  (implode (lit "v10")))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "data_to_word_allocvar"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v16")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_wordProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "sptree_list_insert")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v15")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_get_names"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v19")))]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Assign")))))
                                                                            [Lit (IntLit (int_of_num 1)),
                                                                              Con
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
                                                                                          (implode (lit "Nextfree")))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Assign")))))
                                                                                [Lit (IntLit (int_of_num 5)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_wordProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Op")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "Or"))))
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
                                                                                                  (implode
                                                                                                    (lit "Const_2")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v2")))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_wordProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Shift_2")))))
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
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_wordProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Var_1")))))
                                                                                                    [App Opapp
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "data_to_word_adjust_var"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v10")))]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_wordProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Const_2")))))
                                                                                                    [Let
                                                                                                        (some
                                                                                                          (implode
                                                                                                            (lit "k")))
                                                                                                        (App
                                                                                                          (Arith ast.Sub
                                                                                                            IntT)
                                                                                                          [Let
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
                                                                                                                        («namespace».Long
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "from_labProg"))
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "asm_arch_width_bits")))),
                                                                                                                      App
                                                                                                                        Opapp
                                                                                                                        [Ident
                                                                                                                            («namespace».Long
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "from_labProg"))
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                                                          Ident
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "v16")))]],
                                                                                                                  App
                                                                                                                    Opapp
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
                                                                                                                              "v16")))]])
                                                                                                              (If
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
                                                                                                                        "k"))))),
                                                                                                            Lit
                                                                                                              (IntLit
                                                                                                                (int_of_num
                                                                                                                  1))])
                                                                                                        (If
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
                                                                                                                  "k")))))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_wordProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Store_1")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "from_wordProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Var_1")))))
                                                                                        [Lit (IntLit (int_of_num 1))],
                                                                                      Lit (IntLit (int_of_num 5))],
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
                                                                                                (lit "Assign")))))
                                                                                        [Lit (IntLit (int_of_num 7)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_wordProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Shift_2")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit "Ast"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Lsr")))))
                                                                                                [],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_wordProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Var_1")))))
                                                                                                [App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "data_to_word_adjust_var"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v10")))]],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_wordProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Const_2")))))
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num
                                                                                                        1))]]],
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
                                                                                                    (lit "Assign")))))
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 9)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "from_wordProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Const_2")))))
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0))]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "data_to_word_make_ptr_bits_code"))),
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v16")))],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                9))],
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            7))],
                                                                                                  Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 3))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_wordProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Assign")))))
                                                                                                    [Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            13)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "from_wordProg"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Op")))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Add"))))
                                                                                                            [],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_wordProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Var_1")))))
                                                                                                                [Lit
                                                                                                                    (IntLit
                                                                                                                      (int_of_num
                                                                                                                        1))],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "from_wordProg"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Const_2")))))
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
                                                                                                                                    "asm_arch_bytes")))),
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Long
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "from_labProg"))
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v16")))]]],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "[]"))))
                                                                                                                    []]]]],
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Con
                                                                                                        (some
                                                                                                          («namespace».Long
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "from_wordProg"))
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "Set_1")))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "from_stackProg"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Nextfree")))))
                                                                                                            [],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "from_wordProg"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Op")))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "Add"))))
                                                                                                                [],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "from_wordProg"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Var_1")))))
                                                                                                                    [Lit
                                                                                                                        (IntLit
                                                                                                                          (int_of_num
                                                                                                                            13))],
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Long
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "from_wordProg"))
                                                                                                                            («namespace».Short
                                                                                                                              (implode
                                                                                                                                (lit
                                                                                                                                  "Shift_2")))))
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
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_wordProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Var_1")))))
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    7))],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Long
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "from_wordProg"))
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "Const_2")))))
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
                                                                                                                                  App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Long
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "from_labProg"))
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v16")))]]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "[]"))))
                                                                                                                        []]]]],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Con
                                                                                                            (some
                                                                                                              («namespace».Long
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "from_wordProg"))
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "Assign")))))
                                                                                                            [Lit
                                                                                                                (IntLit
                                                                                                                  (int_of_num
                                                                                                                    11)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_wordProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Op")))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "Add"))))
                                                                                                                    [],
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
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "data_to_word_real_addr"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v16")))],
                                                                                                                          App
                                                                                                                            Opapp
                                                                                                                            [Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "data_to_word_adjust_var"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v14")))]],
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
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "data_to_word_real_offset"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v16")))],
                                                                                                                              App
                                                                                                                                Opapp
                                                                                                                                [Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "data_to_word_adjust_var"))),
                                                                                                                                  Ident
                                                                                                                                    («namespace».Short
                                                                                                                                      (implode
                                                                                                                                        (lit
                                                                                                                                          "v12")))]],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "[]"))))
                                                                                                                            []]]]],
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Con
                                                                                                                (some
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "from_wordProg"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "Mustterminate")))))
                                                                                                                [Con
                                                                                                                    (some
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "from_wordProg"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "Call_1")))))
                                                                                                                    [Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Some"))))
                                                                                                                        [Con
                                                                                                                            none
                                                                                                                            [Con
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
                                                                                                                                              "data_to_word_adjust_var"))),
                                                                                                                                      Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "v17")))],
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "[]"))))
                                                                                                                                    []],
                                                                                                                              Con
                                                                                                                                none
                                                                                                                                [App
                                                                                                                                    Opapp
                                                                                                                                    [Ident
                                                                                                                                        («namespace».Short
                                                                                                                                          (implode
                                                                                                                                            (lit
                                                                                                                                              "data_to_word_adjust_sets"))),
                                                                                                                                      App
                                                                                                                                        Opapp
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "data_to_word_get_names"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v19")))]],
                                                                                                                                  Con
                                                                                                                                    none
                                                                                                                                    [Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Long
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "from_wordProg"))
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "Skip_1")))))
                                                                                                                                        [],
                                                                                                                                      Con
                                                                                                                                        none
                                                                                                                                        [Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v20"))),
                                                                                                                                          Ident
                                                                                                                                            («namespace».Short
                                                                                                                                              (implode
                                                                                                                                                (lit
                                                                                                                                                  "v18")))]]]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "Some"))))
                                                                                                                        [Lit
                                                                                                                            (IntLit
                                                                                                                              (int_of_num
                                                                                                                                41))],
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
                                                                                                                                      "data_to_word_adjust_var"))),
                                                                                                                              Ident
                                                                                                                                («namespace».Short
                                                                                                                                  (implode
                                                                                                                                    (lit
                                                                                                                                      "v10")))],
                                                                                                                          Con
                                                                                                                            (some
                                                                                                                              («namespace».Short
                                                                                                                                (implode
                                                                                                                                  (lit
                                                                                                                                    "::"))))
                                                                                                                            [Lit
                                                                                                                                (IntLit
                                                                                                                                  (int_of_num
                                                                                                                                    11)),
                                                                                                                              Con
                                                                                                                                (some
                                                                                                                                  («namespace».Short
                                                                                                                                    (implode
                                                                                                                                      (lit
                                                                                                                                        "::"))))
                                                                                                                                [Lit
                                                                                                                                    (IntLit
                                                                                                                                      (int_of_num
                                                                                                                                        13)),
                                                                                                                                  Con
                                                                                                                                    (some
                                                                                                                                      («namespace».Short
                                                                                                                                        (implode
                                                                                                                                          (lit
                                                                                                                                            "::"))))
                                                                                                                                    [Lit
                                                                                                                                        (IntLit
                                                                                                                                          (int_of_num
                                                                                                                                            3)),
                                                                                                                                      Con
                                                                                                                                        (some
                                                                                                                                          («namespace».Short
                                                                                                                                            (implode
                                                                                                                                              (lit
                                                                                                                                                "[]"))))
                                                                                                                                        []]]]],
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "None"))))
                                                                                                                        []]],
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]]]]]]]]]]]],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v18"))),
                                                      Lit (IntLit (int_of_num 1))]]))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                      Mat (Ident («namespace».Short (implode (lit "v7"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Skip_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v18")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  Con none
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "data_to_word_list_seq"))),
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
                                                                    [Con
                                                                        (some («namespace».Short (implode (lit "Add"))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_real_addr"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v16")))],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_adjust_var"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v14")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_real_offset"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v16")))],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_adjust_var"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v12")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Assign")))))
                                                                    [Lit (IntLit (int_of_num 3)),
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short (implode (lit "Op")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "Add"))))
                                                                            [],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_real_addr"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v16")))],
                                                                                  App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_adjust_var"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v8")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_real_offset"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v16")))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_adjust_var"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6")))]],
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
                                                                        [Lit (IntLit (int_of_num 5)),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_unit")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Mustterminate")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Call_1")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Con none
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "data_to_word_adjust_var"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v17")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []],
                                                                                          Con none
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "data_to_word_adjust_sets"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "data_to_word_get_names"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v19")))]],
                                                                                              Con none
                                                                                                [Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "from_wordProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Skip_1")))))
                                                                                                    [],
                                                                                                  Con none
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v20"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v18")))]]]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "Some"))))
                                                                                    [Lit (IntLit (int_of_num 41))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit
                                                                                                  "data_to_word_adjust_var"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v10")))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (IntLit (int_of_num 1)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit
                                                                                                (IntLit (int_of_num 3)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 5)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "None"))))
                                                                                    []]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]],
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v18"))),
                                                          Lit (IntLit (int_of_num 1))]]),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Skip_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v18")))])])])])])])]))))))

/- HOL4: from_dataProg_env_88 = write «data_to_word_assign_copyword» data_to_word_assign_copyword_v from_dataProg_env_87 -/
def from_dataProg_env_88 : sem_env v :=
  write (implode (lit "data_to_word_assign_copyword")) data_to_word_assign_copyword_v from_dataProg_env_87

/- HOL4: data_to_word_assign_refarray_v =
  Closure (merge_env from_dataProg_env_88 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v6»
       (Fun «v4»
          (Fun «v3»
             (Fun «v5»
                (Fun «v7»
                   (Fun «v8»
                      (Let (SOME «v1»)
                         (App Opapp
                            [App Opapp
                               [Var (Short «min»);
                                App Opapp
                                  [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                      Var (Short «v2»)]]];
                             App (Arith (Div RoundDown) IntT)
                               [App Opapp
                                  [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v2»)]]]; Lit (IntLit 16)]])
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [App Opapp
                                     [Var (Short «data_to_word_bignumhalt»);
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                        [Lit (IntLit 0);
                                         Con (SOME (Short «::»))
                                           [Con NONE
                                              [Lit (IntLit 1);
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                            Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «data_to_word_allocvar»); Var (Short «v2»)];
                                               Var (Short «v1»)];
                                            App Opapp
                                              [App Opapp
                                                 [Var (Long «from_wordProg» (Short «sptree_list_insert»));
                                                  Con (SOME (Short «::»))
                                                    [Var (Short «v7»);
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v8»); Con (SOME (Short «[]»)) []]]];
                                               App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v5»)]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                              [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con NONE
                                                       [Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                                           Con (SOME (Short «[]»)) []];
                                                        Con NONE
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_sets»);
                                                              App Opapp
                                                                [Var (Short «data_to_word_get_names»); Var (Short «v5»)]];
                                                           Con NONE
                                                             [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                              Con NONE [Var (Short «v6»); Var (Short «v4»)]]]]];
                                                  Con (SOME (Short «Some»)) [Lit (IntLit 10)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                        Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                                            Con (SOME (Short «[]»)) []]]]]];
                             App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])))))))) -/
def data_to_word_assign_refarray_v : v :=
  Closure (merge_env from_dataProg_env_88 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "min"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short
                                        (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                  Ident («namespace».Short (implode (lit "v2")))]]],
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
                                      Ident («namespace».Short (implode (lit "v2")))]]],
                          Lit (IntLit (int_of_num 16))]])
                  (Con none
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_bignumhalt"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v7")))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Move")))))
                                    [Lit (IntLit (int_of_num 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [Lit (IntLit (int_of_num 1)),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_allocvar"))),
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "sptree_list_insert")))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_get_names"))),
                                                  Ident («namespace».Short (implode (lit "v5")))]]],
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
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v3")))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con none
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_sets"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_get_names"))),
                                                                      Ident («namespace».Short (implode (lit "v5")))]],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short (implode (lit "Skip_1")))))
                                                                    [],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v4")))]]]]],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Lit (IntLit (int_of_num 10))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v8")))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "None")))) []]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]]))))))))

/- HOL4: from_dataProg_env_89 = write «data_to_word_assign_refarray» data_to_word_assign_refarray_v from_dataProg_env_88 -/
def from_dataProg_env_89 : sem_env v :=
  write (implode (lit "data_to_word_assign_refarray")) data_to_word_assign_refarray_v from_dataProg_env_88

/- HOL4: data_to_word_assign_fromlist_v =
  Closure (merge_env from_dataProg_env_89 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v5»
       (Fun «v3»
          (Fun «v2»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (Fun «v8»
                         (If
                            (App Equality
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v1»)];
                                      App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v6»)]]; Lit (IntLit 0)];
                                Con (SOME (Short «None»)) []])
                            (Con NONE [Var (Short «data_to_word_giveup»); Var (Short «v3»)])
                            (Con NONE
                               [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                  [App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                              [App (Arith Mul IntT) [Lit (IntLit 16); Var (Short «v6»)]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con NONE
                                                    [Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                        Con (SOME (Short «[]»)) []];
                                                     Con NONE
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_sets»);
                                                           App Opapp
                                                             [Var (Short «data_to_word_get_names»); Var (Short «v4»)]];
                                                        Con NONE
                                                          [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                           Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                               Con (SOME (Short «Some»)) [Lit (IntLit 7)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (IntLit 1); Con (SOME (Short «[]»)) []]]];
                                               Con (SOME (Short «None»)) []]; Con (SOME (Short «[]»)) []]]]];
                                App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))))) -/
def data_to_word_assign_fromlist_v : v :=
  Closure (merge_env from_dataProg_env_89 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v7"))
                (Fun (implode (lit "v8"))
                  (If
                    (App Equality
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v6")))]],
                            Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (Con none
                      [Ident («namespace».Short (implode (lit "data_to_word_giveup"))),
                        Ident («namespace».Short (implode (lit "v3")))])
                    (Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Mustterminate")))))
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
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [App (Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 16)),
                                                Ident («namespace».Short (implode (lit "v6")))]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Call_1")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con none
                                                  [Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con none
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_sets"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_get_names"))),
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
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Lit (IntLit (int_of_num 7))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v8")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (IntLit (int_of_num 1)),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "None")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))))

/- HOL4: from_dataProg_env_90 = write «data_to_word_assign_fromlist» data_to_word_assign_fromlist_v from_dataProg_env_89 -/
def from_dataProg_env_90 : sem_env v :=
  write (implode (lit "data_to_word_assign_fromlist")) data_to_word_assign_fromlist_v from_dataProg_env_89

/- HOL4: data_to_word_assign_booltest_v =
  Closure (merge_env from_dataProg_env_90 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (Fun «v5»
                (Con NONE
                   [Con (SOME (Long «from_wordProg» (Short «If»)))
                      [Con (SOME (Short «Equal_1»)) [];
                       App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                       Con (SOME (Short «Reg_1»)) [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                       Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]; Var (Short «v2»)]))))) -/
def data_to_word_assign_booltest_v : v :=
  Closure (merge_env from_dataProg_env_90 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Con none
              [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                  [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                        Ident («namespace».Short (implode (lit "v4")))],
                    Con (some («namespace».Short (implode (lit "Reg_1"))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v5")))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 2))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Lit (IntLit (int_of_num 0))]]],
                Ident («namespace».Short (implode (lit "v2")))])))))

/- HOL4: from_dataProg_env_91 = write «data_to_word_assign_booltest» data_to_word_assign_booltest_v from_dataProg_env_90 -/
def from_dataProg_env_91 : sem_env v :=
  write (implode (lit "data_to_word_assign_booltest")) data_to_word_assign_booltest_v from_dataProg_env_90

/- HOL4: data_to_word_assign_ptreq_v =
  Closure (merge_env from_dataProg_env_91 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Fun «v4»
             (Con NONE
                [Con (SOME (Long «from_wordProg» (Short «Ptreq»)))
                   [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                    App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                    App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]; Lit (IntLit 2); Lit (IntLit 0)];
                 Var (Short «v2»)])))) -/
def data_to_word_assign_ptreq_v : v :=
  Closure (merge_env from_dataProg_env_91 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con none
            [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Ptreq")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  Lit (IntLit (int_of_num 2)), Lit (IntLit (int_of_num 0))],
              Ident («namespace».Short (implode (lit "v2")))]))))

/- HOL4: from_dataProg_env_92 = write «data_to_word_assign_ptreq» data_to_word_assign_ptreq_v from_dataProg_env_91 -/
def from_dataProg_env_92 : sem_env v :=
  write (implode (lit "data_to_word_assign_ptreq")) data_to_word_assign_ptreq_v from_dataProg_env_91

/- HOL4: data_to_word_assign_issmallnum_v =
  Closure (merge_env from_dataProg_env_92 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v1»
       (Fun «v4»
          (Fun «v3»
             (Fun «v5»
                (Con NONE
                   [If (Var (Short «v1»))
                      (Con (SOME (Long «from_wordProg» (Short «If»)))
                         [Con (SOME (Short «Test»)) [];
                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)];
                          Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]])
                      (Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                         [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [Lit (IntLit 1);
                             Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                               [Con (SOME (Long «Ast» (Short «Ror»))) [];
                                Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                  [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                  [Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»)); Var (Short «v2»)];
                                         Lit (IntLit 1)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))]]];
                          Con (SOME (Long «from_wordProg» (Short «If»)))
                            [Con (SOME (Short «Test»)) []; Lit (IntLit 1); Con (SOME (Short «Imm_1»)) [Lit (IntLit 3)];
                             Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                             Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]]);
                    Var (Short «v4»)]))))) -/
def data_to_word_assign_issmallnum_v : v :=
  Closure (merge_env from_dataProg_env_92 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Con none
              [If (Ident («namespace».Short (implode (lit "v1"))))
                  (Con
                    (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                    [Con (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 2))]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]]])
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Seq_2")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Lit (IntLit (int_of_num 1)),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Shift_2")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_width_bits")))),
                                            Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (IntLit (int_of_num 1))])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                        [Con (some («namespace».Short (implode (lit "Test")))) [], Lit (IntLit (int_of_num 1)),
                          Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 3))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 2))]],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]]]]),
                Ident («namespace».Short (implode (lit "v4")))])))))

/- HOL4: from_dataProg_env_93 =
  write «data_to_word_assign_issmallnum» data_to_word_assign_issmallnum_v from_dataProg_env_92 -/
def from_dataProg_env_93 : sem_env v :=
  write (implode (lit "data_to_word_assign_issmallnum")) data_to_word_assign_issmallnum_v from_dataProg_env_92

/- HOL4: data_to_word_assign_boolnot_v =
  Closure (merge_env from_dataProg_env_93 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Con NONE
             [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v1»)];
                 Con (SOME (Long «from_wordProg» (Short «Op»)))
                   [Con (SOME (Short «Xor»)) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)];
                          Con (SOME (Short «[]»)) []]]]]; Var (Short «v2»)]))) -/
def data_to_word_assign_boolnot_v : v :=
  Closure (merge_env from_dataProg_env_93 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Con none
          [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                    Ident («namespace».Short (implode (lit "v1")))],
                Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Op")))))
                  [Con (some («namespace».Short (implode (lit "Xor")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Var_1")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Const_2")))))
                              [Lit (IntLit (int_of_num 2))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_dataProg_env_94 = write «data_to_word_assign_boolnot» data_to_word_assign_boolnot_v from_dataProg_env_93 -/
def from_dataProg_env_94 : sem_env v :=
  write (implode (lit "data_to_word_assign_boolnot")) data_to_word_assign_boolnot_v from_dataProg_env_93

/- HOL4: data_to_word_assign_wordtest_v =
  Closure (merge_env from_dataProg_env_94 (merge_env from_wordProg_env_403 init_env)) «v4»
    (Fun «v3»
       (Fun «v5»
          (Fun «v6»
             (Fun «v7»
                (Con NONE
                   [Mat (Var (Short «v5»))
                      [(Pcon (SOME (Long «Ast» (Short «Equal_1»))) [],
                        Con (SOME (Long «from_wordProg» (Short «If»)))
                          [Con (SOME (Short «Equal_1»)) [];
                           App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                           Con (SOME (Short «Reg_1»))
                             [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                           Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                              Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                           Con (SOME (Long «from_wordProg» (Short «Assign»)))
                             [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                              Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]);
                       (Pcon (SOME (Long «Ast» (Short «Compare»))) [Pvar «v1»],
                        Mat (Var (Short «v1»))
                          [(Pcon (SOME (Long «Ast» (Short «Lt»))) [],
                            Con (SOME (Long «from_wordProg» (Short «If»)))
                              [Con (SOME (Short «Lower»)) [];
                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                               Con (SOME (Short «Reg_1»))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]);
                           (Pcon (SOME (Long «Ast» (Short «Gt»))) [],
                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) []);
                           (Pcon (SOME (Long «Ast» (Short «Leq»))) [],
                            Con (SOME (Long «from_wordProg» (Short «If»)))
                              [Con (SOME (Short «Notlower»)) [];
                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                               Con (SOME (Short «Reg_1»))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]);
                           (Pcon (SOME (Long «Ast» (Short «Geq»))) [],
                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [])]);
                       (Pcon (SOME (Long «Ast» (Short «Altcompare»))) [Pvar «v2»],
                        Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [])]; Var (Short «v4»)]))))) -/
def data_to_word_assign_wordtest_v : v :=
  Closure (merge_env from_dataProg_env_94 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Con none
              [Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equal_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                        [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Con (some («namespace».Short (implode (lit "Reg_1"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v7")))]],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 2))]],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Pvar (implode (lit "v1"))],
                      Mat (Ident («namespace».Short (implode (lit "v1"))))
                        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v7")))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 2))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]]]),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Gt")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Skip_1")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Notlower")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v6")))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 2))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]]]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Skip_1")))))
                              [])]),
                    (Pcon
                        (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Altcompare")))))
                        [Pvar (implode (lit "v2"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Skip_1")))))
                        [])],
                Ident («namespace».Short (implode (lit "v4")))])))))

/- HOL4: from_dataProg_env_95 = write «data_to_word_assign_wordtest» data_to_word_assign_wordtest_v from_dataProg_env_94 -/
def from_dataProg_env_95 : sem_env v :=
  write (implode (lit "data_to_word_assign_wordtest")) data_to_word_assign_wordtest_v from_dataProg_env_94

/- HOL4: data_to_word_assign_boundscheckbyte_v =
  Closure (merge_env from_dataProg_env_95 (merge_env from_wordProg_env_403 init_env)) «v12»
    (Fun «v9»
       (Fun «v14»
          (Fun «v13»
             (Fun «v16»
                (Fun «v15»
                   (Fun «v10»
                      (Fun «v11»
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Let (SOME «v4»)
                                        (App Opapp
                                           [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v12»)];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]])
                                        (Let (SOME «v3»)
                                           (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v4»)])
                                           (Let (SOME «v2»)
                                              (App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                     Var (Short «v12»)]])
                                              (Let (SOME «v1»)
                                                 (Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [Let (SOME «k»)
                                                          (App (Arith Sub IntT)
                                                             [App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v12»)]];
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldeflen_size»));
                                                                 Var (Short «v12»)]])
                                                          (If
                                                             (App (Test (Compare Lt) IntT)
                                                                [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                             (Var (Short «k»))); Var (Short «v2»)])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»))))
                                                 (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                    [Con (SOME (Short «Sub»)) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                          [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v3»);
                                                           Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [Var (Short «v1»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v12»)]]]; Con (SOME (Short «[]»)) []]]]))))];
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
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                           Var (Short «v12»)]]];
                                                  Con (SOME (Long «Ast» (Short «Ror»))) []];
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v11»)]];
                                            Lit (IntLit 1)]];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [App Opapp
                                              [If (Var (Short «v15»))
                                                 (Fun «v6»
                                                    (Fun «v5»
                                                       (Con (SOME (Long «from_wordProg» (Short «If»)))
                                                          [Con (SOME (Short «Notlower»)) []; Lit (IntLit 1);
                                                           Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)];
                                                           Var (Short «v6»); Var (Short «v5»)])))
                                                 (Fun «v8»
                                                    (Fun «v7»
                                                       (Con (SOME (Long «from_wordProg» (Short «If»)))
                                                          [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                                           Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                                           Var (Short «v8»); Var (Short «v7»)])));
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v13»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]]];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v13»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                         Con (SOME (Short «[]»)) []]]]]; Var (Short «v14»)])))))))) -/
def data_to_word_assign_boundscheckbyte_v : v :=
  Closure (merge_env from_dataProg_env_95 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v14"))
        (Fun (implode (lit "v13"))
          (Fun (implode (lit "v16"))
            (Fun (implode (lit "v15"))
              (Fun (implode (lit "v10"))
                (Fun (implode (lit "v11"))
                  (Con none
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 1)),
                                  Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v10")))]])
                                    (Let (some (implode (lit "v3")))
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Load_1")))))
                                        [Ident («namespace».Short (implode (lit "v4")))])
                                      (Let (some (implode (lit "v2")))
                                        (App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_shift")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                Ident («namespace».Short (implode (lit "v12")))]])
                                        (Let (some (implode (lit "v1")))
                                          (Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode (lit "asm_arch_width_bits")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                              Ident («namespace».Short (implode (lit "v12")))]],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "data_to_word_recordtypeconfigseldeflen_size")))),
                                                          Ident («namespace».Short (implode (lit "v12")))]])
                                                  (If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k"))))),
                                                Ident («namespace».Short (implode (lit "v2")))])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k"))))))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Op")))))
                                            [Con (some («namespace».Short (implode (lit "Sub")))) [],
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
                                                      Ident («namespace».Short (implode (lit "v3"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_wordProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [Ident («namespace».Short (implode (lit "v1")))]],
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
                                                                  Ident («namespace».Short (implode (lit "v12")))]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]))))],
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
                                                              («namespace».Short
                                                                (implode (lit "asm_arch_width_bits")))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldefarch_width")))),
                                                              Ident («namespace».Short (implode (lit "v12")))]]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Ror")))))
                                                    []],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v11")))]],
                                          Lit (IntLit (int_of_num 1))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [If (Ident («namespace».Short (implode (lit "v15"))))
                                                (Fun (implode (lit "v6"))
                                                  (Fun (implode (lit "v5"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "If")))))
                                                      [Con (some («namespace».Short (implode (lit "Notlower")))) [],
                                                        Lit (IntLit (int_of_num 1)),
                                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                          [Lit (IntLit (int_of_num 3))],
                                                        Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v5")))])))
                                                (Fun (implode (lit "v8"))
                                                  (Fun (implode (lit "v7"))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "If")))))
                                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                                        Lit (IntLit (int_of_num 3)),
                                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                          [Lit (IntLit (int_of_num 1))],
                                                        Ident («namespace».Short (implode (lit "v8"))),
                                                        Ident («namespace».Short (implode (lit "v7")))]))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 2))]]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Ident («namespace».Short (implode (lit "v14")))]))))))))

/- HOL4: from_dataProg_env_96 =
  write «data_to_word_assign_boundscheckbyte» data_to_word_assign_boundscheckbyte_v from_dataProg_env_95 -/
def from_dataProg_env_96 : sem_env v :=
  write (implode (lit "data_to_word_assign_boundscheckbyte")) data_to_word_assign_boundscheckbyte_v from_dataProg_env_95

/- HOL4: data_to_word_assign_boundscheckbit_v =
  Closure (merge_env from_dataProg_env_96 (merge_env from_wordProg_env_403 init_env)) «v7»
    (Fun «v11»
       (Fun «v9»
          (Fun «v8»
             (Fun «v10»
                (Fun «v5»
                   (Fun «v6»
                      (Con NONE
                         [App Opapp
                            [Var (Short «data_to_word_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Let (SOME «v4»)
                                     (App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v7»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]])
                                     (Let (SOME «v3»)
                                        (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v4»)])
                                        (Let (SOME «v2»)
                                           (App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v7»)]])
                                           (Let (SOME «v1»)
                                              (Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v7»)]];
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                              Var (Short «v7»)]])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»))); Var (Short «v2»)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»))))
                                              (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                 [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                                  Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                    [Con (SOME (Short «Sub»)) [];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                          [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v3»);
                                                           Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [Var (Short «v1»)]];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [App Opapp
                                                                [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v7»)]]]; Con (SOME (Short «[]»)) []]]];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 3)]]))))];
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
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v7»)]]]; Con (SOME (Long «Ast» (Short «Ror»))) []];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                         Lit (IntLit 1)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                      Con (SOME (Short «[]»)) []]]]]; Var (Short «v9»)]))))))) -/
def data_to_word_assign_boundscheckbit_v : v :=
  Closure (merge_env from_dataProg_env_96 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v9"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v10"))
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
                                Let (some (implode (lit "v4")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v5")))]])
                                  (Let (some (implode (lit "v3")))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Load_1")))))
                                      [Ident («namespace».Short (implode (lit "v4")))])
                                    (Let (some (implode (lit "v2")))
                                      (App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "asm_arch_shift")))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                              Ident («namespace».Short (implode (lit "v7")))]])
                                      (Let (some (implode (lit "v1")))
                                        (Let (some (implode (lit "k")))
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
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v7")))]],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                                        Ident («namespace».Short (implode (lit "v7")))]])
                                                (If
                                                  (App (Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k"))))),
                                              Ident («namespace».Short (implode (lit "v2")))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k"))))))
                                        (Con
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
                                                          («namespace».Short (implode (lit "Shift_2")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lsr")))))
                                                          [],
                                                        Ident («namespace».Short (implode (lit "v3"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_bytes")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v7")))]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 3))]]))))],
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
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v7")))]]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ror")))))
                                                  []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))]],
                                        Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 2))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v8")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Ident («namespace».Short (implode (lit "v9")))])))))))

/- HOL4: from_dataProg_env_97 =
  write «data_to_word_assign_boundscheckbit» data_to_word_assign_boundscheckbit_v from_dataProg_env_96 -/
def from_dataProg_env_97 : sem_env v :=
  write (implode (lit "data_to_word_assign_boundscheckbit")) data_to_word_assign_boundscheckbit_v from_dataProg_env_96

/- HOL4: data_to_word_assign_boundscheckarray_v =
  Closure (merge_env from_dataProg_env_97 (merge_env from_wordProg_env_403 init_env)) «v5»
    (Fun «v9»
       (Fun «v7»
          (Fun «v6»
             (Fun «v8»
                (Fun «v10»
                   (Fun «v4»
                      (Con NONE
                         [App Opapp
                            [Var (Short «data_to_word_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Let (SOME «v3»)
                                     (App Opapp
                                        [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v5»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]])
                                     (Let (SOME «v2»)
                                        (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v3»)])
                                        (Let (SOME «v1»)
                                           (Let (SOME «k»)
                                              (App (Arith Sub IntT)
                                                 [App Opapp
                                                    [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v5»)]];
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                     Var (Short «v5»)]])
                                              (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                 (Lit (IntLit 0)) (Var (Short «k»))))
                                           (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                              [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v2»);
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]])))];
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
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v5»)]]]; Con (SOME (Long «Ast» (Short «Ror»))) []];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                         Lit (IntLit 1)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                      Con (SOME (Short «[]»)) []]]]]; Var (Short «v7»)]))))))) -/
def data_to_word_assign_boundscheckarray_v : v :=
  Closure (merge_env from_dataProg_env_97 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v10"))
              (Fun (implode (lit "v4"))
                (Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 1)),
                                Let (some (implode (lit "v3")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v10")))]])
                                  (Let (some (implode (lit "v2")))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Load_1")))))
                                      [Ident («namespace».Short (implode (lit "v3")))])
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
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                    Ident («namespace».Short (implode (lit "v5")))]],
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                                Ident («namespace».Short (implode (lit "v5")))]])
                                        (If
                                          (App (Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k"))))))
                                      (Con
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
                                            [Ident («namespace».Short (implode (lit "v1")))]])))],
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
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v5")))]]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ror")))))
                                                  []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v4")))]],
                                        Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 2))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Ident («namespace».Short (implode (lit "v7")))])))))))

/- HOL4: from_dataProg_env_98 =
  write «data_to_word_assign_boundscheckarray» data_to_word_assign_boundscheckarray_v from_dataProg_env_97 -/
def from_dataProg_env_98 : sem_env v :=
  write (implode (lit "data_to_word_assign_boundscheckarray")) data_to_word_assign_boundscheckarray_v
    from_dataProg_env_97

/- HOL4: data_to_word_assign_boundscheckblock_v =
  Closure (merge_env from_dataProg_env_98 (merge_env from_wordProg_env_403 init_env)) «v5»
    (Fun «v9»
       (Fun «v7»
          (Fun «v6»
             (Fun «v8»
                (Fun «v10»
                   (Fun «v4»
                      (Con NONE
                         [App Opapp
                            [Var (Short «data_to_word_list_seq»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                  [Con (SOME (Short «Test»)) [];
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)];
                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                   Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Let (SOME «v3»)
                                        (App Opapp
                                           [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v5»)];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v10»)]])
                                        (Let (SOME «v2»)
                                           (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v3»)])
                                           (Let (SOME «v1»)
                                              (Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                           Var (Short «v5»)]];
                                                     App Opapp
                                                       [Var
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                        Var (Short «v5»)]])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»))))
                                              (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                 [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v2»);
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v1»)]])))]];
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
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v5»)]]]; Con (SOME (Long «Ast» (Short «Ror»))) []];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)]];
                                         Lit (IntLit 1)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Lower»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                      Con (SOME (Short «[]»)) []]]]]; Var (Short «v7»)]))))))) -/
def data_to_word_assign_boundscheckblock_v : v :=
  Closure (merge_env from_dataProg_env_98 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v6"))
          (Fun (implode (lit "v8"))
            (Fun (implode (lit "v10"))
              (Fun (implode (lit "v4"))
                (Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Test")))) [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 1)),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [Lit (IntLit (int_of_num 1)),
                                    Let (some (implode (lit "v3")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v10")))]])
                                      (Let (some (implode (lit "v2")))
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Load_1")))))
                                          [Ident («namespace».Short (implode (lit "v3")))])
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
                                                            («namespace».Short
                                                              (implode
                                                                (lit
                                                                  "data_to_word_recordtypeconfigseldefarch_width")))),
                                                        Ident («namespace».Short (implode (lit "v5")))]],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                                    Ident («namespace».Short (implode (lit "v5")))]])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k"))))))
                                          (Con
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
                                                [Ident («namespace».Short (implode (lit "v1")))]])))]],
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
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefarch_width")))),
                                                            Ident («namespace».Short (implode (lit "v5")))]]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ror")))))
                                                  []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v4")))]],
                                        Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Lower")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Reg_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 2))]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Assign")))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Ident («namespace».Short (implode (lit "v7")))])))))))

/- HOL4: from_dataProg_env_99 =
  write «data_to_word_assign_boundscheckblock» data_to_word_assign_boundscheckblock_v from_dataProg_env_98 -/
def from_dataProg_env_99 : sem_env v :=
  write (implode (lit "data_to_word_assign_boundscheckblock")) data_to_word_assign_boundscheckblock_v
    from_dataProg_env_98

/- HOL4: data_to_word_assign_equal_v =
  Closure (merge_env from_dataProg_env_99 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 5);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «And»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 5);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                            Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)];
                                               Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                    [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                       [Con (SOME (Short «Some»))
                                                          [Con NONE
                                                             [Con (SOME (Short «::»))
                                                                [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                              Con NONE
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_adjust_sets»);
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_get_names»);
                                                                       Var (Short «v4»)]];
                                                                 Con NONE
                                                                   [Con (SOME (Long «from_wordProg» (Short «Skip_1»)))
                                                                      []; Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                        Con (SOME (Short «Some»)) [Lit (IntLit 21)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (IntLit 1);
                                                           Con (SOME (Short «::»))
                                                             [Lit (IntLit 3); Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Short «None»)) []]];
                                                  Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [Lit (IntLit 3);
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 1)]]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                            Con (SOME (Short «[]»)) []]]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_equal_v : v :=
  Closure (merge_env from_dataProg_env_99 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 1)),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [App Opapp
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
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))]]],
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
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 3))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Test")))) [],
                                            Lit (IntLit (int_of_num 5)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                                Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 3))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Skip_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Seq_2")))))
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
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con none
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "data_to_word_adjust_sets"))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "data_to_word_get_names"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v4")))]],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_wordProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Skip_1")))))
                                                                              [],
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v5"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))]]]]],
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Lit (IntLit (int_of_num 21))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 1)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (IntLit (int_of_num 3)),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "None")))) []]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [Lit (IntLit (int_of_num 3)),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 1))]]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                                Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 3))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 2))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 0))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_100 = write «data_to_word_assign_equal» data_to_word_assign_equal_v from_dataProg_env_99 -/
def from_dataProg_env_100 : sem_env v :=
  write (implode (lit "data_to_word_assign_equal")) data_to_word_assign_equal_v from_dataProg_env_99

/- HOL4: data_to_word_assign_polycompare_v =
  Closure (merge_env from_dataProg_env_100 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                  [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                     [Con (SOME (Short «Some»))
                                        [Con NONE
                                           [Con (SOME (Short «::»)) [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                            Con NONE
                                              [App Opapp
                                                 [Var (Short «data_to_word_adjust_sets»);
                                                  App Opapp [Var (Short «data_to_word_get_names»); Var (Short «v4»)]];
                                               Con NONE
                                                 [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                  Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                      Con (SOME (Short «Some»)) [Lit (IntLit 21)];
                                      Con (SOME (Short «::»))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                         Con (SOME (Short «::»))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                            Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                      Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                        [Con (SOME (Long «Ast» (Short «Lsl»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Sub»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)];
                                                  Con (SOME (Short «[]»)) []]]];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]];
                                   Con (SOME (Short «[]»)) []]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_polycompare_v : v :=
  Closure (merge_env from_dataProg_env_100 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                            Con none
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_sets"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_get_names"))),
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
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Lit (IntLit (int_of_num 21))],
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
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 1))]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_101 =
  write «data_to_word_assign_polycompare» data_to_word_assign_polycompare_v from_dataProg_env_100 -/
def from_dataProg_env_101 : sem_env v :=
  write (implode (lit "data_to_word_assign_polycompare")) data_to_word_assign_polycompare_v from_dataProg_env_100

/- HOL4: data_to_word_assign_less_v =
  Closure (merge_env from_dataProg_env_101 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 5);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Or»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 5);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                            Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                              [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v4»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 19)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Short «::»))
                                                          [Lit (IntLit 3); Con (SOME (Short «[]»)) []]];
                                                     Con (SOME (Short «None»)) []]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 3);
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Less_1»)) []; Lit (IntLit 1);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 3)];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                            Con (SOME (Short «[]»)) []]]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_less_v : v :=
  Closure (merge_env from_dataProg_env_101 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 1)),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [App Opapp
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
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))]]],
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
                                          [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 3))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Test")))) [],
                                            Lit (IntLit (int_of_num 5)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Seq_2")))))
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
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con none
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_adjust_sets"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "data_to_word_get_names"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v4")))]],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Skip_1")))))
                                                                          [],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v5"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v3")))]]]]],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Lit (IntLit (int_of_num 19))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "None")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [Lit (IntLit (int_of_num 3)),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 1))]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                                Lit (IntLit (int_of_num 1)),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 3))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 2))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 0))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_102 = write «data_to_word_assign_less» data_to_word_assign_less_v from_dataProg_env_101 -/
def from_dataProg_env_102 : sem_env v :=
  write (implode (lit "data_to_word_assign_less")) data_to_word_assign_less_v from_dataProg_env_101

/- HOL4: data_to_word_assign_lesseq_v =
  Closure (merge_env from_dataProg_env_102 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                  [Lit (IntLit 1);
                                   Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 5);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Or»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 5);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                            Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                            Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                              [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v4»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 19)];
                                                     Con (SOME (Short «::»))
                                                       [Lit (IntLit 1);
                                                        Con (SOME (Short «::»))
                                                          [Lit (IntLit 3); Con (SOME (Short «[]»)) []]];
                                                     Con (SOME (Short «None»)) []]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 3);
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Notless»)) []; Lit (IntLit 3);
                                               Con (SOME (Short «Reg_1»)) [Lit (IntLit 1)];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                            Con (SOME (Short «[]»)) []]]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_lesseq_v : v :=
  Closure (merge_env from_dataProg_env_102 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 1)),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [App Opapp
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
                                          («namespace».Short (implode (lit "Var_1")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))]]],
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
                                          [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [Lit (IntLit (int_of_num 3))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Test")))) [],
                                            Lit (IntLit (int_of_num 5)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Skip_1")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Seq_2")))))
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
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con none
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_adjust_sets"))),
                                                                        App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "data_to_word_get_names"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v4")))]],
                                                                    Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "from_wordProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Skip_1")))))
                                                                          [],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v5"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v3")))]]]]],
                                                        Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Lit (IntLit (int_of_num 19))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (IntLit (int_of_num 1)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (IntLit (int_of_num 3)),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]],
                                                        Con (some («namespace».Short (implode (lit "None")))) []]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [Lit (IntLit (int_of_num 3)),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 1))]]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Con (some («namespace».Short (implode (lit "Notless")))) [],
                                                Lit (IntLit (int_of_num 3)),
                                                Con (some («namespace».Short (implode (lit "Reg_1"))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 2))]],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [Lit (IntLit (int_of_num 0))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_103 = write «data_to_word_assign_lesseq» data_to_word_assign_lesseq_v from_dataProg_env_102 -/
def from_dataProg_env_103 : sem_env v :=
  write (implode (lit "data_to_word_assign_lesseq")) data_to_word_assign_lesseq_v from_dataProg_env_102

/- HOL4: data_to_word_assign_lengthblock_v =
  Closure (merge_env from_dataProg_env_103 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v10»
       (Fun «v8»
          (Fun «v7»
             (Fun «v9»
                (Fun «v5»
                   (Con NONE
                      [Con (SOME (Long «from_wordProg» (Short «If»)))
                         [Con (SOME (Short «Test»)) [];
                          App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)];
                          Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                             Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                          Con (SOME (Long «from_wordProg» (Short «Assign»)))
                            [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                             Let (SOME «v4»)
                               (App Opapp
                                  [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v6»)];
                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]])
                               (Let (SOME «v3») (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v4»)])
                                  (Let (SOME «v2»)
                                     (Let (SOME «k»)
                                        (App (Arith Sub IntT)
                                           [App Opapp
                                              [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                  Var (Short «v6»)]];
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                               Var (Short «v6»)]])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»))))
                                     (Let (SOME «v1»)
                                        (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                           [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v3»);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]])
                                        (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                           [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v1»);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]))))]];
                       Var (Short «v8»)])))))) -/
def data_to_word_assign_lengthblock_v : v :=
  Closure (merge_env from_dataProg_env_103 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v5"))
              (Con none
                [Con (some («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "If")))))
                    [Con (some («namespace».Short (implode (lit "Test")))) [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Con (some («namespace».Short (implode (lit "Imm_1")))) [Lit (IntLit (int_of_num 1))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_wordProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Let (some (implode (lit "v4")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                    Ident («namespace».Short (implode (lit "v6")))],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                    Ident («namespace».Short (implode (lit "v5")))]])
                            (Let (some (implode (lit "v3")))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Load_1")))))
                                [Ident («namespace».Short (implode (lit "v4")))])
                              (Let (some (implode (lit "v2")))
                                (Let (some (implode (lit "k")))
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
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                          Ident («namespace».Short (implode (lit "v6")))]])
                                  (If
                                    (App (Test (Compare Lt) IntT)
                                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                                (Let (some (implode (lit "v1")))
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsr")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v3"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Ident («namespace».Short (implode (lit "v2")))]])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Shift_2")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lsl")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 1))]]))))]],
                  Ident («namespace».Short (implode (lit "v8")))]))))))

/- HOL4: from_dataProg_env_104 =
  write «data_to_word_assign_lengthblock» data_to_word_assign_lengthblock_v from_dataProg_env_103 -/
def from_dataProg_env_104 : sem_env v :=
  write (implode (lit "data_to_word_assign_lengthblock")) data_to_word_assign_lengthblock_v from_dataProg_env_103

/- HOL4: data_to_word_assign_length_v =
  Closure (merge_env from_dataProg_env_104 (merge_env from_wordProg_env_403 init_env)) «v6»
    (Fun «v10»
       (Fun «v8»
          (Fun «v7»
             (Fun «v9»
                (Fun «v5»
                   (Con NONE
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                          Let (SOME «v4»)
                            (App Opapp
                               [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v6»)];
                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v5»)]])
                            (Let (SOME «v3») (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v4»)])
                               (Let (SOME «v2»)
                                  (Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v6»)]];
                                         App Opapp
                                           [Var
                                              (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                            Var (Short «v6»)]])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»))))
                                  (Let (SOME «v1»)
                                     (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v3»);
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v2»)]])
                                     (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                        [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v1»);
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]]))))];
                       Var (Short «v8»)])))))) -/
def data_to_word_assign_length_v : v :=
  Closure (merge_env from_dataProg_env_104 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v8"))
        (Fun (implode (lit "v7"))
          (Fun (implode (lit "v9"))
            (Fun (implode (lit "v5"))
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Let (some (implode (lit "v4")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v5")))]])
                        (Let (some (implode (lit "v3")))
                          (Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Load_1")))))
                            [Ident («namespace».Short (implode (lit "v4")))])
                          (Let (some (implode (lit "v2")))
                            (Let (some (implode (lit "k")))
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
                                          Ident («namespace».Short (implode (lit "v6")))]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                      Ident («namespace».Short (implode (lit "v6")))]])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                            (Let (some (implode (lit "v1")))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Shift_2")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v3"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Ident («namespace».Short (implode (lit "v2")))]])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Shift_2")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsl")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v1"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 1))]]))))],
                  Ident («namespace».Short (implode (lit "v8")))]))))))

/- HOL4: from_dataProg_env_105 = write «data_to_word_assign_length» data_to_word_assign_length_v from_dataProg_env_104 -/
def from_dataProg_env_105 : sem_env v :=
  write (implode (lit "data_to_word_assign_length")) data_to_word_assign_length_v from_dataProg_env_104

/- HOL4: data_to_word_assign_lengthbyte_v =
  Closure (merge_env from_dataProg_env_105 (merge_env from_wordProg_env_403 init_env)) «v8»
    (Fun «v6»
       (Fun «v10»
          (Fun «v9»
             (Fun «v11»
                (Fun «v7»
                   (Con NONE
                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)];
                          Let (SOME «v5»)
                            (App Opapp
                               [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v8»)];
                                App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]])
                            (Let (SOME «v4») (Con (SOME (Long «from_wordProg» (Short «Load_1»))) [Var (Short «v5»)])
                               (Let (SOME «v3»)
                                  (Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [Let (SOME «k»)
                                           (App (Arith Sub IntT)
                                              [App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                     Var (Short «v8»)]];
                                               App Opapp
                                                 [Var (Long «from_labProg» (Short «asm_arch_shift»));
                                                  App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                     Var (Short «v8»)]]])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                            Var (Short «v8»)]])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»))))
                                  (Let (SOME «v2»)
                                     (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                        [Con (SOME (Long «Ast» (Short «Lsr»))) []; Var (Short «v4»);
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Var (Short «v3»)]])
                                     (Let (SOME «v1»)
                                        (Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Sub»)) [];
                                            Con (SOME (Short «::»))
                                              [Var (Short «v2»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                    [App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_bytes»));
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                           Var (Short «v8»)]]]; Con (SOME (Short «[]»)) []]]])
                                        (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                           [Con (SOME (Long «Ast» (Short «Lsl»))) []; Var (Short «v1»);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 1)]])))))];
                       Var (Short «v10»)])))))) -/
def data_to_word_assign_lengthbyte_v : v :=
  Closure (merge_env from_dataProg_env_105 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v10"))
        (Fun (implode (lit "v9"))
          (Fun (implode (lit "v11"))
            (Fun (implode (lit "v7"))
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_wordProg")) («namespace».Short (implode (lit "Assign")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Let (some (implode (lit "v5")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                Ident («namespace».Short (implode (lit "v8")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                Ident («namespace».Short (implode (lit "v7")))]])
                        (Let (some (implode (lit "v4")))
                          (Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Load_1")))))
                            [Ident («namespace».Short (implode (lit "v5")))])
                          (Let (some (implode (lit "v3")))
                            (Let (some (implode (lit "k")))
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
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "asm_arch_shift")))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefarch_width")))),
                                                Ident («namespace».Short (implode (lit "v8")))]]])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldeflen_size")))),
                                      Ident («namespace».Short (implode (lit "v8")))]])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                            (Let (some (implode (lit "v2")))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Shift_2")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lsr")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v4"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Ident («namespace».Short (implode (lit "v3")))]])
                              (Let (some (implode (lit "v1")))
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con (some («namespace».Short (implode (lit "Sub")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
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
                                                        Ident («namespace».Short (implode (lit "v8")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Shift_2")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lsl")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v1"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 1))]])))))],
                  Ident («namespace».Short (implode (lit "v10")))]))))))

/- HOL4: from_dataProg_env_106 =
  write «data_to_word_assign_lengthbyte» data_to_word_assign_lengthbyte_v from_dataProg_env_105 -/
def from_dataProg_env_106 : sem_env v :=
  write (implode (lit "data_to_word_assign_lengthbyte")) data_to_word_assign_lengthbyte_v from_dataProg_env_105

/- HOL4: data_to_word_assign_tagleneq_v =
  Closure (merge_env from_dataProg_env_106 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v7»
       (Fun «v4»
          (Fun «v3»
             (Fun «v6»
                (Fun «v8»
                   (Fun «v5»
                      (Fun «v9»
                         (If
                            (Log Andalso (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                               (App (Arith Not BoolT)
                                  [App Opapp [Var (Short «backend_common_is_exn_tag»); Var (Short «v8»)]]))
                            (If
                               (App (Test (Compare Lt) IntT)
                                  [Var (Short «v8»);
                                   App (Arith (Div RoundDown) IntT)
                                     [App Opapp
                                        [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                         App Opapp
                                           [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                            App Opapp
                                              [Var
                                                 (Long «from_labProg»
                                                    (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                               Var (Short «v2»)]]]; Lit (IntLit 4)]])
                               (Con NONE
                                  [Con (SOME (Long «from_wordProg» (Short «If»)))
                                     [Con (SOME (Short «Equal_1»)) [];
                                      App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)];
                                      Con (SOME (Short «Imm_1»))
                                        [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v8»)]];
                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                   Var (Short «v4»)])
                               (Con NONE
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Var (Short «v4»)]))
                            (If
                               (Log Andalso
                                  (App (Test (Compare Lt) IntT)
                                     [Var (Short «v8»);
                                      Let (SOME «k»)
                                        (App (Arith Sub IntT)
                                           [App Opapp
                                              [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldeftag_bits»));
                                                  Var (Short «v2»)]]; Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))])
                                  (App (Test (Compare Lt) IntT)
                                     [Var (Short «v5»);
                                      Let (SOME «k»)
                                        (App (Arith Sub IntT)
                                           [App Opapp
                                              [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                               App Opapp
                                                 [Var
                                                    (Long «from_labProg»
                                                       (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                                                  Var (Short «v2»)]]; Lit (IntLit 1)])
                                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                           (Lit (IntLit 0)) (Var (Short «k»)))]))
                               (Con NONE
                                  [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «And»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_all_ones»);
                                                           App Opapp
                                                             [Var
                                                                (Long «from_stackProg»
                                                                   (Short «data_to_word_small_shift_length»));
                                                              Var (Short «v2»)]]; Lit (IntLit 0)]];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                         Con (SOME (Short «Imm_1»))
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «int_bitwise_int_or»);
                                                  App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_ptr_bits»); Var (Short «v2»)];
                                                        Var (Short «v8»)]; Var (Short «v5»)]]; Lit (IntLit 1)]];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]];
                                   Var (Short «v4»)])
                               (Mat
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «data_to_word_encode_header»); Var (Short «v2»)];
                                         App (Arith Mul IntT) [Lit (IntLit 4); Var (Short «v8»)]]; Var (Short «v5»)])
                                  [(Pcon (SOME (Short «None»)) [],
                                    Con NONE
                                      [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                         [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                          Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                       Var (Short «v4»)]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                    Con NONE
                                      [App Opapp
                                         [Var (Short «data_to_word_list_seq»);
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                               [Lit (IntLit 1);
                                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                             Con (SOME (Short «::»))
                                               [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                  [Con (SOME (Short «Test»)) [];
                                                   App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)];
                                                   Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                                   Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                   Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                     [Lit (IntLit 1);
                                                      Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «data_to_word_real_addr»); Var (Short «v2»)];
                                                            App Opapp
                                                              [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]]]]];
                                                Con (SOME (Short «::»))
                                                  [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                     [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                                      Con (SOME (Short «Imm_1»)) [Var (Short «v1»)];
                                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                                         Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                           [Lit (IntLit 2)]];
                                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                        [App Opapp
                                                           [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                                         Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                           [Lit (IntLit 0)]]]; Con (SOME (Short «[]»)) []]]]];
                                       Var (Short «v4»)])])))))))))) -/
def data_to_word_assign_tagleneq_v : v :=
  Closure (merge_env from_dataProg_env_106 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v8"))
              (Fun (implode (lit "v5"))
                (Fun (implode (lit "v9"))
                  (If
                    (Log Andalso
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                      (App (Arith ast.Not BoolT)
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "backend_common_is_exn_tag"))),
                              Ident («namespace».Short (implode (lit "v8")))]]))
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                          Ident («namespace».Short (implode (lit "v2")))]]],
                              Lit (IntLit (int_of_num 4))]])
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "If")))))
                            [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                [App (Arith ast.Mul IntT)
                                    [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v8")))]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 2))]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]]],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Ident («namespace».Short (implode (lit "v4")))]))
                    (If
                      (Log Andalso
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeftag_bits")))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Lit (IntLit (int_of_num 1))])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Let (some (implode (lit "k")))
                              (App (Arith ast.Sub IntT)
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                                          Ident («namespace».Short (implode (lit "v2")))]],
                                  Lit (IntLit (int_of_num 1))])
                              (If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]))
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Seq_2")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Lit (IntLit (int_of_num 1)),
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
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v9")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "data_to_word_all_ones"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_stackProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_small_shift_length")))),
                                                              Ident («namespace».Short (implode (lit "v2")))]],
                                                      Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "If")))))
                                [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                  Lit (IntLit (int_of_num 1)),
                                  Con (some («namespace».Short (implode (lit "Imm_1"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "data_to_word_ptr_bits"))),
                                                          Ident («namespace».Short (implode (lit "v2")))],
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Ident («namespace».Short (implode (lit "v5")))]],
                                          Lit (IntLit (int_of_num 1))]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 2))]],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Assign")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 0))]]]],
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_to_word_encode_header"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                App (Arith ast.Mul IntT)
                                  [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v8")))]],
                            Ident («namespace».Short (implode (lit "v5")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Ident («namespace».Short (implode (lit "v4")))]),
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
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "If")))))
                                              [Con (some («namespace».Short (implode (lit "Test")))) [],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                  [Lit (IntLit (int_of_num 1))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Skip_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Assign")))))
                                                  [Lit (IntLit (int_of_num 1)),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Load_1")))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_real_addr"))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_var"))),
                                                                Ident («namespace».Short (implode (lit "v9")))]]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "If")))))
                                                  [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                                    Lit (IntLit (int_of_num 1)),
                                                    Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                      [Ident («namespace».Short (implode (lit "v1")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v3")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 2))]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Assign")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v3")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 0))]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Ident («namespace».Short (implode (lit "v4")))])]))))))))))

/- HOL4: from_dataProg_env_107 =
  write «data_to_word_assign_tagleneq» data_to_word_assign_tagleneq_v from_dataProg_env_106 -/
def from_dataProg_env_107 : sem_env v :=
  write (implode (lit "data_to_word_assign_tagleneq")) data_to_word_assign_tagleneq_v from_dataProg_env_106

/- HOL4: data_to_word_assign_leneq_v =
  Closure (merge_env from_dataProg_env_107 (merge_env from_wordProg_env_403 init_env)) «v7»
    (Fun «v5»
       (Fun «v9»
          (Fun «v8»
             (Fun «v11»
                (Fun «v10»
                   (Fun «v6»
                      (If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)])
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Test»)) [];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                              [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                 [App Opapp
                                                    [App Opapp [Var (Short «data_to_word_real_addr»); Var (Short «v7»)];
                                                     App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                 [Let (SOME «k»)
                                                    (App (Arith Sub IntT)
                                                       [App Opapp
                                                          [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                           App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v7»)]];
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldeflen_size»));
                                                           Var (Short «v7»)]])
                                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                       (Lit (IntLit 0)) (Var (Short «k»)))]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                         Con (SOME (Short «[]»)) []]]]]; Var (Short «v9»)])
                         (If
                            (App (Test (Compare Lt) IntT)
                               [Var (Short «v10»);
                                Let (SOME «k»)
                                  (App (Arith Sub IntT)
                                     [App Opapp
                                        [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                         App Opapp
                                           [Var
                                              (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                                            Var (Short «v7»)]]; Lit (IntLit 1)])
                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                     (Var (Short «k»)))])
                            (Con NONE
                               [Con (SOME (Long «from_wordProg» (Short «Seq_2»)))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «And»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Short «data_to_word_all_ones»);
                                                        App (Arith Add IntT)
                                                          [App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short «data_to_word_recordtypeconfigseldeflen_bits»));
                                                              Var (Short «v7»)]; Lit (IntLit 1)]]; Lit (IntLit 0)]];
                                               Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Long «from_wordProg» (Short «If»)))
                                     [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                      Con (SOME (Short «Imm_1»))
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «int_bitwise_int_or»);
                                               App Opapp
                                                 [App Opapp
                                                    [App Opapp [Var (Short «data_to_word_ptr_bits»); Var (Short «v7»)];
                                                     Lit (IntLit 0)]; Var (Short «v10»)]]; Lit (IntLit 1)]];
                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                      Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                         Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]]];
                                Var (Short «v9»)])
                            (If
                               (App (Test (Compare Lt) IntT)
                                  [Var (Short «v10»);
                                   App Opapp
                                     [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                      App Opapp
                                        [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                         App Opapp
                                           [Var
                                              (Long «from_labProg»
                                                 (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                            Var (Short «v7»)]]]])
                               (Con NONE
                                  [App Opapp
                                     [Var (Short «data_to_word_list_seq»);
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Test»)) [];
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                               Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                               Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                 [Lit (IntLit 1);
                                                  Let (SOME «v4»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_real_addr»); Var (Short «v7»)];
                                                        App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]])
                                                    (Let (SOME «v3»)
                                                       (Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                          [Var (Short «v4»)])
                                                       (Let (SOME «v2»)
                                                          (Let (SOME «k»)
                                                             (App (Arith Sub IntT)
                                                                [App Opapp
                                                                   [Var
                                                                      (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                                    App Opapp
                                                                      [Var
                                                                         (Long «from_labProg»
                                                                            (Short
                                                                               «data_to_word_recordtypeconfigseldefarch_width»));
                                                                       Var (Short «v7»)]];
                                                                 App Opapp
                                                                   [Var
                                                                      (Long «from_labProg»
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldeflen_size»));
                                                                    Var (Short «v7»)]])
                                                             (If
                                                                (App (Test (Compare Lt) IntT)
                                                                   [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                                (Var (Short «k»))))
                                                          (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                             [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                              Var (Short «v3»);
                                                              Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                [Var (Short «v2»)]])))]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                 [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                                  Con (SOME (Short «Imm_1»)) [Var (Short «v10»)];
                                                  Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 2)]];
                                                  Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 0)]]]; Con (SOME (Short «[]»)) []]]]];
                                   Var (Short «v9»)])
                               (Con NONE
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                      Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Var (Short «v9»)])))))))))) -/
def data_to_word_assign_leneq_v : v :=
  Closure (merge_env from_dataProg_env_107 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v9"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v11"))
            (Fun (implode (lit "v10"))
              (Fun (implode (lit "v6"))
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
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
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "If")))))
                                    [Con (some («namespace».Short (implode (lit "Test")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Skip_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 1)),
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
                                                    («namespace».Short (implode (lit "Load_1")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_real_addr"))),
                                                          Ident («namespace».Short (implode (lit "v7")))],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_adjust_var"))),
                                                          Ident («namespace».Short (implode (lit "v6")))]]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Let (some (implode (lit "k")))
                                                    (App (Arith ast.Sub IntT)
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode (lit "asm_arch_width_bits")))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                Ident («namespace».Short (implode (lit "v7")))]],
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldeflen_size")))),
                                                            Ident («namespace».Short (implode (lit "v7")))]])
                                                    (If
                                                      (App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Lit (IntLit (int_of_num 0))])
                                                      (Lit (IntLit (int_of_num 0)))
                                                      (Ident («namespace».Short (implode (lit "k")))))]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                          Lit (IntLit (int_of_num 1)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [Lit (IntLit (int_of_num 0))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v8")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 2))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v8")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Ident («namespace».Short (implode (lit "v9")))])
                  (If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Let (some (implode (lit "k")))
                          (App (Arith ast.Sub IntT)
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "data_to_word_recordtypeconfigseldeflen_bits")))),
                                      Ident («namespace».Short (implode (lit "v7")))]],
                              Lit (IntLit (int_of_num 1))])
                          (If
                            (App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                    (Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "Seq_2")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Lit (IntLit (int_of_num 1)),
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
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v6")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_all_ones"))),
                                                        App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldeflen_bits")))),
                                                                Ident («namespace».Short (implode (lit "v7")))],
                                                            Lit (IntLit (int_of_num 1))]],
                                                    Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Con (some («namespace».Short (implode (lit "Equal_1")))) [], Lit (IntLit (int_of_num 1)),
                                Con (some («namespace».Short (implode (lit "Imm_1"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "int_bitwise_int_or"))),
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_ptr_bits"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Lit (IntLit (int_of_num 0))],
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        Lit (IntLit (int_of_num 1))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 2))]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "Assign")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]]]],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v10"))),
                          App Opapp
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
                                      Ident («namespace».Short (implode (lit "v7")))]]]])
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
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Con (some («namespace».Short (implode (lit "Test")))) [],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [Lit (IntLit (int_of_num 1))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Skip_1")))))
                                            [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Lit (IntLit (int_of_num 1)),
                                              Let (some (implode (lit "v4")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_real_addr"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v6")))]])
                                                (Let (some (implode (lit "v3")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Load_1")))))
                                                    [Ident («namespace».Short (implode (lit "v4")))])
                                                  (Let (some (implode (lit "v2")))
                                                    (Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "asm_arch_width_bits")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "data_to_word_recordtypeconfigseldeflen_size")))),
                                                              Ident («namespace».Short (implode (lit "v7")))]])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k"))))))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Shift_2")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lsr")))))
                                                          [],
                                                        Ident («namespace».Short (implode (lit "v3"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Ident («namespace».Short (implode (lit "v2")))]])))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "If")))))
                                            [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Ident («namespace».Short (implode (lit "v10")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 2))]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Assign")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 0))]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                          Ident («namespace».Short (implode (lit "v9")))])
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "Assign")))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Ident («namespace».Short (implode (lit "v9")))]))))))))))

/- HOL4: from_dataProg_env_108 = write «data_to_word_assign_leneq» data_to_word_assign_leneq_v from_dataProg_env_107 -/
def from_dataProg_env_108 : sem_env v :=
  write (implode (lit "data_to_word_assign_leneq")) data_to_word_assign_leneq_v from_dataProg_env_107

/- HOL4: data_to_word_assign_tageq_v =
  Closure (merge_env from_dataProg_env_108 (merge_env from_wordProg_env_403 init_env)) «v3»
    (Fun «v7»
       (Fun «v5»
          (Fun «v4»
             (Fun «v6»
                (Fun «v8»
                   (Fun «v9»
                      (If
                         (App (Test (Compare Lt) IntT)
                            [Var (Short «v8»);
                             App (Arith (Div RoundDown) IntT)
                               [App Opapp
                                  [App Opapp [Var (Short «exp»); Lit (IntLit 2)];
                                   App Opapp
                                     [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                      App Opapp
                                        [Var
                                           (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                         Var (Short «v3»)]]]; Lit (IntLit 4)]])
                         (Con NONE
                            [App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Test»)) [];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)];
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 1);
                                            Let (SOME «v2»)
                                              (App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v9»)])
                                              (Let (SOME «v1»)
                                                 (Con (SOME (Long «from_wordProg» (Short «Load_1»)))
                                                    [App Opapp
                                                       [App Opapp
                                                          [Var (Short «data_to_word_real_addr»); Var (Short «v3»)];
                                                        Var (Short «v2»)]])
                                                 (Con (SOME (Long «from_wordProg» (Short «Shift_2»)))
                                                    [Con (SOME (Long «Ast» (Short «Lsr»))) [];
                                                     Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                       [Con (SOME (Short «And»)) [];
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v1»);
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_tag_mask»);
                                                                    Var (Short «v3»)]]; Con (SOME (Short «[]»)) []]]];
                                                     Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                       [Lit (IntLit 3)]]))]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Imm_1»))
                                              [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v8»)]];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 2)]];
                                            Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                                               Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]];
                                         Con (SOME (Short «[]»)) []]]]]; Var (Short «v5»)])
                         (Con NONE
                            [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                               [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v4»)];
                                Con (SOME (Long «from_wordProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Var (Short «v5»)])))))))) -/
def data_to_word_assign_tageq_v : v :=
  Closure (merge_env from_dataProg_env_108 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Fun (implode (lit "v8"))
              (Fun (implode (lit "v9"))
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v8"))),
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
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v9")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "If")))))
                                    [Con (some («namespace».Short (implode (lit "Test")))) [],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v9")))],
                                      Con (some («namespace».Short (implode (lit "Imm_1"))))
                                        [Lit (IntLit (int_of_num 1))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Skip_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "Assign")))))
                                        [Lit (IntLit (int_of_num 1)),
                                          Let (some (implode (lit "v2")))
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                Ident («namespace».Short (implode (lit "v9")))])
                                            (Let (some (implode (lit "v1")))
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Load_1")))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "data_to_word_real_addr"))),
                                                          Ident («namespace».Short (implode (lit "v3")))],
                                                      Ident («namespace».Short (implode (lit "v2")))]])
                                              (Con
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
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Con (some («namespace».Short (implode (lit "And")))) [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_tag_mask"))),
                                                                      Ident («namespace».Short (implode (lit "v3")))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Const_2")))))
                                                    [Lit (IntLit (int_of_num 3))]]))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "from_wordProg"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                          Lit (IntLit (int_of_num 1)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [App (Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 2)),
                                                  Ident («namespace».Short (implode (lit "v8")))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 2))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Const_2")))))
                                                [Lit (IntLit (int_of_num 0))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                      Ident («namespace».Short (implode (lit "v5")))])
                  (Con none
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
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Ident («namespace».Short (implode (lit "v5")))]))))))))

/- HOL4: from_dataProg_env_109 = write «data_to_word_assign_tageq» data_to_word_assign_tageq_v from_dataProg_env_108 -/
def from_dataProg_env_109 : sem_env v :=
  write (implode (lit "data_to_word_assign_tageq")) data_to_word_assign_tageq_v from_dataProg_env_108

/- HOL4: data_to_word_assign_add_v =
  Closure (merge_env from_dataProg_env_109 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Addoverflow»))
                                        [Lit (IntLit 1);
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                         Lit (IntLit 3)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                                  Con (SOME (Short «[]»)) []]]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Test»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                           [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con NONE
                                                    [Con (SOME (Short «::»))
                                                       [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                     Con NONE
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_sets»);
                                                           App Opapp
                                                             [Var (Short «data_to_word_get_names»); Var (Short «v4»)]];
                                                        Con NONE
                                                          [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                           Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                               Con (SOME (Short «Some»)) [Lit (IntLit 13)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                     Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                           [Lit (IntLit 2);
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                         Con (SOME (Short «[]»)) []]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_add_v : v :=
  Closure (merge_env from_dataProg_env_109 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Addoverflow"))))
                                      [Lit (IntLit (int_of_num 1)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Lit (IntLit (int_of_num 3))]]],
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
                                      [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                        Ident («namespace».Short (implode (lit "v6")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v7")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Test")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Skip_1")))))
                                          [],
                                        Con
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
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con none
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_sets"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_get_names"))),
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
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Lit (IntLit (int_of_num 13))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "None")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Move")))))
                                          [Lit (IntLit (int_of_num 2)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_110 = write «data_to_word_assign_add» data_to_word_assign_add_v from_dataProg_env_109 -/
def from_dataProg_env_110 : sem_env v :=
  write (implode (lit "data_to_word_assign_add")) data_to_word_assign_add_v from_dataProg_env_109

/- HOL4: data_to_word_assign_sub_v =
  Closure (merge_env from_dataProg_env_110 (merge_env from_wordProg_env_403 init_env)) «v1»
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
                               [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                  [Con (SOME (Short «Arith»))
                                     [Con (SOME (Short «Suboverflow»))
                                        [Lit (IntLit 1);
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                         App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                         Lit (IntLit 3)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 3);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                                  Con (SOME (Short «[]»)) []]]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «If»)))
                                        [Con (SOME (Short «Test»)) []; Lit (IntLit 3);
                                         Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                         Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                         Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                           [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                              [Con (SOME (Short «Some»))
                                                 [Con NONE
                                                    [Con (SOME (Short «::»))
                                                       [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                     Con NONE
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_sets»);
                                                           App Opapp
                                                             [Var (Short «data_to_word_get_names»); Var (Short «v4»)]];
                                                        Con NONE
                                                          [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                           Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                               Con (SOME (Short «Some»)) [Lit (IntLit 14)];
                                               Con (SOME (Short «::»))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                     Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                           [Lit (IntLit 2);
                                            Con (SOME (Short «::»))
                                              [Con NONE
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                  Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                         Con (SOME (Short «[]»)) []]]]]];
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_sub_v : v :=
  Closure (merge_env from_dataProg_env_110 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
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
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_wordProg"))
                                  («namespace».Short (implode (lit "Inst_1")))))
                              [Con (some («namespace».Short (implode (lit "Arith"))))
                                  [Con (some («namespace».Short (implode (lit "Suboverflow"))))
                                      [Lit (IntLit (int_of_num 1)),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Lit (IntLit (int_of_num 3))]]],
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
                                      [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                        Ident («namespace».Short (implode (lit "v6")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_wordProg"))
                                                          («namespace».Short (implode (lit "Var_1")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v7")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Test")))) [],
                                        Lit (IntLit (int_of_num 3)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Skip_1")))))
                                          [],
                                        Con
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
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con none
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_sets"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_get_names"))),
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
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Lit (IntLit (int_of_num 14))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "None")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Move")))))
                                          [Lit (IntLit (int_of_num 2)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_111 = write «data_to_word_assign_sub» data_to_word_assign_sub_v from_dataProg_env_110 -/
def from_dataProg_env_111 : sem_env v :=
  write (implode (lit "data_to_word_assign_sub")) data_to_word_assign_sub_v from_dataProg_env_110

/- HOL4: data_to_word_assign_mult_v =
  Closure (merge_env from_dataProg_env_111 (merge_env from_wordProg_env_403 init_env)) «v1»
    (Fun «v5»
       (Fun «v3»
          (Fun «v2»
             (Fun «v4»
                (Fun «v6»
                   (Fun «v7»
                      (Con NONE
                         [If
                            (App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_imul»));
                                Var (Short «v1»)])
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
                                                          (Long «from_labProg»
                                                             (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                        Var (Short «v1»)]]]; Con (SOME (Long «Ast» (Short «Asr»))) []];
                                            App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                         Lit (IntLit 1)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Imul»))
                                              [Lit (IntLit 1); Lit (IntLit 1);
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                               Lit (IntLit 3)]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 3);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Or»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                                        Con (SOME (Short «[]»)) []]]]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Test»)) []; Lit (IntLit 3);
                                               Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                               Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                               Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v4»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 15)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                 [Lit (IntLit 2);
                                                  Con (SOME (Short «::»))
                                                    [Con NONE
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                        Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                               Con (SOME (Short «[]»)) []]]]]]])
                            (App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                        [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                        [Con (SOME (Short «Arith»))
                                           [Con (SOME (Short «Longmul»))
                                              [Lit (IntLit 3); Lit (IntLit 1); Lit (IntLit 1);
                                               App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 3);
                                            Con (SOME (Long «from_wordProg» (Short «Op»)))
                                              [Con (SOME (Short «Or»)) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 3)];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                       [Con (SOME (Short «And»)) [];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                             [Lit (IntLit 1)];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «from_wordProg» (Short «Op»)))
                                                                [Con (SOME (Short «Or»)) [];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_adjust_var»);
                                                                          Var (Short «v6»)]];
                                                                    Con (SOME (Short «::»))
                                                                      [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                                         [App Opapp
                                                                            [Var (Short «data_to_word_adjust_var»);
                                                                             Var (Short «v7»)]];
                                                                       Con (SOME (Short «[]»)) []]]];
                                                              Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]];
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
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v1»)]]];
                                                        Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 1)];
                                                  Lit (IntLit 1)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «If»)))
                                                 [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 3);
                                                  Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)];
                                                  Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                  Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                    [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                       [Con (SOME (Short «Some»))
                                                          [Con NONE
                                                             [Con (SOME (Short «::»))
                                                                [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                              Con NONE
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_adjust_sets»);
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_get_names»);
                                                                       Var (Short «v4»)]];
                                                                 Con NONE
                                                                   [Con (SOME (Long «from_wordProg» (Short «Skip_1»)))
                                                                      []; Con NONE [Var (Short «v5»); Var (Short «v3»)]]]]];
                                                        Con (SOME (Short «Some»)) [Lit (IntLit 15)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v6»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v7»)]; Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Short «None»)) []]]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                    [Lit (IntLit 2);
                                                     Con (SOME (Short «::»))
                                                       [Con NONE
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v2»)];
                                                           Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                                  Con (SOME (Short «[]»)) []]]]]]]]);
                          App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))))) -/
def data_to_word_assign_mult_v : v :=
  Closure (merge_env from_dataProg_env_111 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v2"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v6"))
              (Fun (implode (lit "v7"))
                (Con none
                  [If
                      (App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_imul")))),
                          Ident («namespace».Short (implode (lit "v1")))])
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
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
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                              Ident («namespace».Short (implode (lit "v6")))]],
                                      Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Imul"))))
                                            [Lit (IntLit (int_of_num 1)), Lit (IntLit (int_of_num 1)),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Lit (IntLit (int_of_num 3))]]],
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
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                              Ident («namespace».Short (implode (lit "v6")))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "Var_1")))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "If")))))
                                            [Con (some («namespace».Short (implode (lit "Test")))) [],
                                              Lit (IntLit (int_of_num 3)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Skip_1")))))
                                                [],
                                              Con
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
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con none
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_sets"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "data_to_word_get_names"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v4")))]],
                                                                  Con none
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_wordProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Skip_1")))))
                                                                        [],
                                                                      Con none
                                                                        [Ident («namespace».Short (implode (lit "v5"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v3")))]]]]],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Lit (IntLit (int_of_num 15))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Con (some («namespace».Short (implode (lit "None")))) []]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Move")))))
                                                [Lit (IntLit (int_of_num 2)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "data_to_word_adjust_var"))),
                                                              Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (IntLit (int_of_num 1))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                      (App Opapp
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
                                        («namespace».Short (implode (lit "Var_1")))))
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                          Ident («namespace».Short (implode (lit "v6")))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "Inst_1")))))
                                    [Con (some («namespace».Short (implode (lit "Arith"))))
                                        [Con (some («namespace».Short (implode (lit "Longmul"))))
                                            [Lit (IntLit (int_of_num 3)), Lit (IntLit (int_of_num 1)),
                                              Lit (IntLit (int_of_num 1)),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v7")))]]]],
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
                                            [Con (some («namespace».Short (implode (lit "Or")))) [],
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
                                                                        («namespace».Short (implode (lit "Op")))))
                                                                    [Con (some («namespace».Short (implode (lit "Or"))))
                                                                        [],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Var_1")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "data_to_word_adjust_var"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "from_wordProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_1")))))
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit
                                                                                              "data_to_word_adjust_var"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v7")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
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
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                      Ident («namespace».Short (implode (lit "v1")))]]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lsr")))))
                                                            []],
                                                      Lit (IntLit (int_of_num 1))],
                                                  Lit (IntLit (int_of_num 1))]],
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
                                                  Con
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con none
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_sets"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_get_names"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4")))]],
                                                                      Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Skip_1")))))
                                                                            [],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v3")))]]]]],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Lit (IntLit (int_of_num 15))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v7")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
                                                          Con (some («namespace».Short (implode (lit "None")))) []]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                        («namespace».Short (implode (lit "Move")))))
                                                    [Lit (IntLit (int_of_num 2)),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con none
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v2")))],
                                                              Lit (IntLit (int_of_num 1))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]])))))))

/- HOL4: from_dataProg_env_112 = write «data_to_word_assign_mult» data_to_word_assign_mult_v from_dataProg_env_111 -/
def from_dataProg_env_112 : sem_env v :=
  write (implode (lit "data_to_word_assign_mult")) data_to_word_assign_mult_v from_dataProg_env_111

/- HOL4: data_to_word_assign_div_v =
  Closure (merge_env from_dataProg_env_112 (merge_env from_wordProg_env_403 init_env)) «v2»
    (Fun «v6»
       (Fun «v4»
          (Fun «v3»
             (Fun «v5»
                (Fun «v7»
                   (Fun «v8»
                      (Con NONE
                         [If
                            (App Opapp
                               [Var (Long «from_labProg» (Short «data_to_word_recordtypeconfigseldefhas_idiv»));
                                Var (Short «v2»)])
                            (Let (SOME «v1»)
                               (App Opapp
                                  [Var (Short «data_to_word_list_seq»);
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «data_to_word_smalldivmod»);
                                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                            Var (Short «v7»)]; Var (Short «v8»)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                           [Lit (IntLit 5);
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
                                                                   (Short
                                                                      «data_to_word_recordtypeconfigseldefarch_width»));
                                                              Var (Short «v2»)]]];
                                                     Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 1)];
                                               Let (SOME «k»)
                                                 (App (Arith Sub IntT)
                                                    [App Opapp
                                                       [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                        App Opapp
                                                          [Var
                                                             (Long «from_labProg»
                                                                (Short «data_to_word_recordtypeconfigseldefarch_width»));
                                                           Var (Short «v2»)]]; Lit (IntLit 2)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»)))]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «If»)))
                                              [Con (SOME (Short «Equal_1»)) []; Lit (IntLit 5);
                                               Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                               Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                 [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                    [Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Con (SOME (Short «::»))
                                                             [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                           Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_sets»);
                                                                 App Opapp
                                                                   [Var (Short «data_to_word_get_names»);
                                                                    Var (Short «v5»)]];
                                                              Con NONE
                                                                [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                                 Con NONE
                                                                   [Var (Short «v6»);
                                                                    App (Arith Add IntT)
                                                                      [Var (Short «v4»); Lit (IntLit 1)]]]]]];
                                                     Con (SOME (Short «Some»)) [Lit (IntLit 16)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]];
                                               Con (SOME (Long «from_wordProg» (Short «Assign»)))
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
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v2»)]]];
                                                           Con (SOME (Long «Ast» (Short «Lsl»))) []]; Lit (IntLit 1)];
                                                     Lit (IntLit 1)]]]; Con (SOME (Short «[]»)) []]]]])
                               (App Opapp
                                  [Var (Short «data_to_word_list_seq»);
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Or»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                                  Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                            If
                                              (Log Orelse
                                                 (App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefhas_div»));
                                                     Var (Short «v2»)])
                                                 (App Opapp
                                                    [Var
                                                       (Long «from_labProg»
                                                          (Short «data_to_word_recordtypeconfigseldefhas_longdiv»));
                                                     Var (Short «v2»)]))
                                              (Con (SOME (Long «from_wordProg» (Short «If»)))
                                                 [Con (SOME (Short «Less_1»)) []; Lit (IntLit 1);
                                                  Con (SOME (Short «Imm_1»)) [Lit (IntLit 0)]; Var (Short «v1»);
                                                  App Opapp
                                                    [Var (Short «data_to_word_list_seq»);
                                                     Con (SOME (Short «::»))
                                                       [If
                                                          (App Opapp
                                                             [Var
                                                                (Long «from_labProg»
                                                                   (Short «data_to_word_recordtypeconfigseldefhas_div»));
                                                              Var (Short «v2»)])
                                                          (Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                             [Con (SOME (Short «Arith»))
                                                                [Con (SOME (Short «Div_1»))
                                                                   [Lit (IntLit 1);
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v7»)];
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_adjust_var»);
                                                                       Var (Short «v8»)]]]])
                                                          (App Opapp
                                                             [Var (Short «data_to_word_list_seq»);
                                                              Con (SOME (Short «::»))
                                                                [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                                   [Lit (IntLit 1);
                                                                    Con (SOME (Long «from_wordProg» (Short «Const_2»)))
                                                                      [Lit (IntLit 0)]];
                                                                 Con (SOME (Short «::»))
                                                                   [Con (SOME (Long «from_wordProg» (Short «Inst_1»)))
                                                                      [Con (SOME (Short «Arith»))
                                                                         [Con (SOME (Short «Longdiv»))
                                                                            [Lit (IntLit 1); Lit (IntLit 3);
                                                                             Lit (IntLit 1);
                                                                             App Opapp
                                                                               [Var (Short «data_to_word_adjust_var»);
                                                                                Var (Short «v7»)];
                                                                             App Opapp
                                                                               [Var (Short «data_to_word_adjust_var»);
                                                                                Var (Short «v8»)]]]];
                                                                    Con (SOME (Short «[]»)) []]]]);
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                                             [Lit (IntLit 1);
                                                              App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «data_to_word_shiftvar»);
                                                                          App Opapp
                                                                            [Var
                                                                               (Long «from_labProg»
                                                                                  (Short «asm_arch_width_bits»));
                                                                             App Opapp
                                                                               [Var
                                                                                  (Long «from_labProg»
                                                                                     (Short
                                                                                        «data_to_word_recordtypeconfigseldefarch_width»));
                                                                                Var (Short «v2»)]]];
                                                                       Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                                                    Lit (IntLit 1)]; Lit (IntLit 1)]];
                                                           Con (SOME (Short «[]»)) []]]]]) (Var (Short «v1»));
                                            Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                              [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con NONE
                                                       [Con (SOME (Short «::»))
                                                          [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                        Con NONE
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_sets»);
                                                              App Opapp
                                                                [Var (Short «data_to_word_get_names»); Var (Short «v5»)]];
                                                           Con NONE
                                                             [Con (SOME (Long «from_wordProg» (Short «Skip_1»))) [];
                                                              Con NONE [Var (Short «v6»); Var (Short «v4»)]]]]];
                                                  Con (SOME (Short «Some»)) [Lit (IntLit 16)];
                                                  Con (SOME (Short «::»))
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)];
                                                        Con (SOME (Short «[]»)) []]]; Con (SOME (Short «None»)) []]]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                              [Lit (IntLit 2);
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v3»)];
                                                     Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                            Con (SOME (Short «[]»)) []]]]]))
                            (App Opapp
                               [Var (Short «data_to_word_list_seq»);
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                     [Lit (IntLit 1);
                                      Con (SOME (Long «from_wordProg» (Short «Op»)))
                                        [Con (SOME (Short «Or»)) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                              [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»)))
                                                 [App Opapp [Var (Short «data_to_word_adjust_var»); Var (Short «v8»)]];
                                               Con (SOME (Short «[]»)) []]]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «from_wordProg» (Short «Assign»)))
                                        [Lit (IntLit 1);
                                         Con (SOME (Long «from_wordProg» (Short «Op»)))
                                           [Con (SOME (Short «Or»)) [];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «from_wordProg» (Short «Var_1»))) [Lit (IntLit 1)];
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
                                                                         (Short
                                                                            «data_to_word_recordtypeconfigseldefarch_width»));
                                                                    Var (Short «v2»)]]];
                                                           Con (SOME (Long «Ast» (Short «Lsr»))) []]; Lit (IntLit 1)];
                                                     Let (SOME «k»)
                                                       (App (Arith Sub IntT)
                                                          [App Opapp
                                                             [Var (Long «from_labProg» (Short «asm_arch_width_bits»));
                                                              App Opapp
                                                                [Var
                                                                   (Long «from_labProg»
                                                                      (Short
                                                                         «data_to_word_recordtypeconfigseldefarch_width»));
                                                                 Var (Short «v2»)]]; Lit (IntLit 1)])
                                                       (If
                                                          (App (Test (Compare Lt) IntT)
                                                             [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                          (Var (Short «k»)))]; Con (SOME (Short «[]»)) []]]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «from_wordProg» (Short «If»)))
                                           [Con (SOME (Short «Test»)) []; Lit (IntLit 1);
                                            Con (SOME (Short «Imm_1»)) [Lit (IntLit 1)];
                                            App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «data_to_word_smallnumdivcall»);
                                                                 App (Test (Compare Lt) IntT)
                                                                   [Lit (IntLit 0); Lit (IntLit 0)]]; Var (Short «v6»)];
                                                           App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                                                        Var (Short «v3»)]; Var (Short «v5»)]; Var (Short «v7»)];
                                               Var (Short «v8»)];
                                            App Opapp
                                              [Var (Short «data_to_word_list_seq»);
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «from_wordProg» (Short «Mustterminate»)))
                                                    [Con (SOME (Long «from_wordProg» (Short «Call_1»)))
                                                       [Con (SOME (Short «Some»))
                                                          [Con NONE
                                                             [Con (SOME (Short «::»))
                                                                [Lit (IntLit 1); Con (SOME (Short «[]»)) []];
                                                              Con NONE
                                                                [App Opapp
                                                                   [Var (Short «data_to_word_adjust_sets»);
                                                                    App Opapp
                                                                      [Var (Short «data_to_word_get_names»);
                                                                       Var (Short «v5»)]];
                                                                 Con NONE
                                                                   [Con (SOME (Long «from_wordProg» (Short «Skip_1»)))
                                                                      []; Con NONE [Var (Short «v6»); Var (Short «v4»)]]]]];
                                                        Con (SOME (Short «Some»)) [Lit (IntLit 16)];
                                                        Con (SOME (Short «::»))
                                                          [App Opapp
                                                             [Var (Short «data_to_word_adjust_var»); Var (Short «v7»)];
                                                           Con (SOME (Short «::»))
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v8»)]; Con (SOME (Short «[]»)) []]];
                                                        Con (SOME (Short «None»)) []]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «from_wordProg» (Short «Move»)))
                                                       [Lit (IntLit 2);
                                                        Con (SOME (Short «::»))
                                                          [Con NONE
                                                             [App Opapp
                                                                [Var (Short «data_to_word_adjust_var»);
                                                                 Var (Short «v3»)]; Lit (IntLit 1)];
                                                           Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]];
                                         Con (SOME (Short «[]»)) []]]]]);
                          App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 2)]]))))))) -/
def data_to_word_assign_div_v : v :=
  Closure (merge_env from_dataProg_env_112 (merge_env from_wordProg_env_403 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v8"))
                (Con none
                  [If
                      (App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "data_to_word_recordtypeconfigseldefhas_idiv")))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "data_to_word_smalldivmod"))),
                                            App (Test (Compare Lt) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v8")))],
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
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_shiftvar"))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode (lit "asm_arch_width_bits")))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                Ident («namespace».Short (implode (lit "v2")))]]],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lsr")))))
                                                      []],
                                                Lit (IntLit (int_of_num 1))],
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
                                                                  (lit
                                                                    "data_to_word_recordtypeconfigseldefarch_width")))),
                                                          Ident («namespace».Short (implode (lit "v2")))]],
                                                  Lit (IntLit (int_of_num 2))])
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
                                              («namespace».Short (implode (lit "If")))))
                                          [Con (some («namespace».Short (implode (lit "Equal_1")))) [],
                                            Lit (IntLit (int_of_num 5)),
                                            Con (some («namespace».Short (implode (lit "Imm_1"))))
                                              [Lit (IntLit (int_of_num 1))],
                                            Con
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
                                                                Con (some («namespace».Short (implode (lit "[]")))) []],
                                                            Con none
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_adjust_sets"))),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_get_names"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v5")))]],
                                                                Con none
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Skip_1")))))
                                                                      [],
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                                        App (Arith ast.Add IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v4"))),
                                                                            Lit (IntLit (int_of_num 1))]]]]]],
                                                    Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Lit (IntLit (int_of_num 16))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v7")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_var"))),
                                                                Ident («namespace».Short (implode (lit "v8")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                    Con (some («namespace».Short (implode (lit "None")))) []]],
                                            Con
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
                                                                          («namespace».Short (implode (lit "v2")))]]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Lsl")))))
                                                              []],
                                                        Lit (IntLit (int_of_num 1))],
                                                    Lit (IntLit (int_of_num 1))]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                        (App Opapp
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
                                      [Con (some («namespace».Short (implode (lit "Or")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                    Ident («namespace».Short (implode (lit "v7")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                      («namespace».Short (implode (lit "Var_1")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v8")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Con (some («namespace».Short (implode (lit "Test")))) [],
                                        Lit (IntLit (int_of_num 1)),
                                        Con (some («namespace».Short (implode (lit "Imm_1"))))
                                          [Lit (IntLit (int_of_num 1))],
                                        If
                                          (Log Orelse
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode (lit "data_to_word_recordtypeconfigseldefhas_div")))),
                                                Ident («namespace».Short (implode (lit "v2")))])
                                            (App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short
                                                      (implode
                                                        (lit "data_to_word_recordtypeconfigseldefhas_longdiv")))),
                                                Ident («namespace».Short (implode (lit "v2")))]))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "If")))))
                                            [Con (some («namespace».Short (implode (lit "Less_1")))) [],
                                              Lit (IntLit (int_of_num 1)),
                                              Con (some («namespace».Short (implode (lit "Imm_1"))))
                                                [Lit (IntLit (int_of_num 0))],
                                              Ident («namespace».Short (implode (lit "v1"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_list_seq"))),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [If
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "data_to_word_recordtypeconfigseldefhas_div")))),
                                                            Ident («namespace».Short (implode (lit "v2")))])
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_wordProg"))
                                                              («namespace».Short (implode (lit "Inst_1")))))
                                                          [Con (some («namespace».Short (implode (lit "Arith"))))
                                                              [Con (some («namespace».Short (implode (lit "Div_1"))))
                                                                  [Lit (IntLit (int_of_num 1)),
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_adjust_var"))),
                                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                                    App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "data_to_word_adjust_var"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v8")))]]]])
                                                        (App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_list_seq"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_wordProg"))
                                                                      («namespace».Short (implode (lit "Assign")))))
                                                                  [Lit (IntLit (int_of_num 1)),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long
                                                                          (implode (lit "from_wordProg"))
                                                                          («namespace».Short (implode (lit "Inst_1")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "Arith"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "Longdiv"))))
                                                                              [Lit (IntLit (int_of_num 1)),
                                                                                Lit (IntLit (int_of_num 3)),
                                                                                Lit (IntLit (int_of_num 1)),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_adjust_var"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "data_to_word_adjust_var"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v8")))]]]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]),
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
                                                                                  (implode
                                                                                    (lit "data_to_word_shiftvar"))),
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_labProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "asm_arch_width_bits")))),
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
                                                                          Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Lsl")))))
                                                                            []],
                                                                      Lit (IntLit (int_of_num 1))],
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                          (Ident («namespace».Short (implode (lit "v1")))),
                                        Con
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
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con none
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "data_to_word_adjust_sets"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_to_word_get_names"))),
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
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Lit (IntLit (int_of_num 16))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_to_word_adjust_var"))),
                                                            Ident («namespace».Short (implode (lit "v8")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                Con (some («namespace».Short (implode (lit "None")))) []]]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "from_wordProg"))
                                              («namespace».Short (implode (lit "Move")))))
                                          [Lit (IntLit (int_of_num 2)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
                      (App Opapp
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
                                    [Con (some («namespace».Short (implode (lit "Or")))) [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "Var_1")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "data_to_word_adjust_var"))),
                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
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
                                        [Con (some («namespace».Short (implode (lit "Or")))) [],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "from_wordProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Lit (IntLit (int_of_num 1))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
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
                                                                            («namespace».Short (implode (lit "v2")))]]],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lsr")))))
                                                                []],
                                                          Lit (IntLit (int_of_num 1))],
                                                      Let (some (implode (lit "k")))
                                                        (App (Arith ast.Sub IntT)
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "asm_arch_width_bits")))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit
                                                                              "data_to_word_recordtypeconfigseldefarch_width")))),
                                                                    Ident («namespace».Short (implode (lit "v2")))]],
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
                                            («namespace».Short (implode (lit "If")))))
                                        [Con (some («namespace».Short (implode (lit "Test")))) [],
                                          Lit (IntLit (int_of_num 1)),
                                          Con (some («namespace».Short (implode (lit "Imm_1"))))
                                            [Lit (IntLit (int_of_num 1))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "data_to_word_smallnumdivcall"))),
                                                                      App (Test (Compare Lt) IntT)
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Lit (IntLit (int_of_num 0))]],
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Ident («namespace».Short (implode (lit "v3")))],
                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          App Opapp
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con none
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "data_to_word_adjust_sets"))),
                                                                          App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "data_to_word_get_names"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))]],
                                                                      Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "from_wordProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Skip_1")))))
                                                                            [],
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v6"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v4")))]]]]],
                                                          Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Lit (IntLit (int_of_num 16))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "data_to_word_adjust_var"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]],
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
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "data_to_word_adjust_var"))),
                                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (IntLit (int_of_num 1))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 2))]])))))))

/- HOL4: from_dataProg_env_113 = write «data_to_word_assign_div» data_to_word_assign_div_v from_dataProg_env_112 -/
def from_dataProg_env_113 : sem_env v :=
  write (implode (lit "data_to_word_assign_div")) data_to_word_assign_div_v from_dataProg_env_112

end from_dataProg
